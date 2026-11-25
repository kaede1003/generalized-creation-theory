#!/usr/bin/env python3
"""Write per-participant, per-session probe counts from OpenNeuro ds001787 v1.1.1."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
import csv
from decimal import Decimal, InvalidOperation
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys


REVISION = "ffbea891000d0d2b81f8780e57def420e4cb01a7"
EVENT_MANIFEST = "07b496efb99108e62fe8340a40e660e14386c1b2600dee8190d2beb4d75e0465"
EEG_SIDECAR_MANIFEST = "e33626635886e57ec5a35d9e327538f14712e81499abb40b8bae720380759ec8"
METADATA = {
    "participants.tsv": "306d86d218197bddc0d89ed2cac78972c2114c6b77a93fa3e26bf22f64a66230",
    "participants.json": "7be33f386a22fe240237e0aa49290fbf19f58aaea6b54920918d77ab36102cd2",
    "task-meditation_events.json": "99b377aa03f522dce59addfec4643f36f90b865266111c3db5381a4d686c31d4",
}
EVENT_FIELDS = ["onset", "duration", "trial_type", "response_time", "sample", "value"]


def check_digest(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label} SHA-256 mismatch: {actual}")


def read_manifest(root, paths, expected, label):
    manifest = sha256()
    files = {}
    for path in sorted(paths):
        data = (root / path).read_bytes()
        manifest.update(f"{sha256(data).hexdigest()}  {path.as_posix()}\n".encode("ascii"))
        files[path] = data
    check_digest(manifest.hexdigest(), expected, label)
    return files


def read_tsv(data):
    return csv.DictReader(io.StringIO(data.decode("utf-8")), delimiter="\t")


def seconds(value):
    return format(value.normalize(), "f")


def summarize_session(path, events, sidecar, participants):
    participant, session = path.parts[:2]
    reader = read_tsv(events)
    if reader.fieldnames != EVENT_FIELDS:
        raise ValueError(f"{path}: unexpected event fields")
    metadata = json.loads(sidecar, parse_float=Decimal)
    rate = metadata["SamplingFrequency"]
    recording_end = Decimal(metadata["RecordingDuration"])
    if rate != 256 or metadata["RecordingType"] != "continuous":
        raise ValueError(f"{path}: expected a continuous 256 Hz recording")

    previous_onset = None
    probes, responses = [], []
    event_types = Counter()
    for row in reader:
        onset = Decimal(row["onset"])
        sample = Decimal(row["sample"])
        if (
            not 0 <= onset < recording_end
            or onset * rate != sample
            or sample != sample.to_integral_value()
            or (previous_onset is not None and onset <= previous_onset)
        ):
            raise ValueError(f"{path}:{reader.line_num}: unaligned or unordered event time")
        previous_onset = onset
        kind = row["trial_type"]
        event_types[kind] += 1
        if kind == "stimulus":
            probes.append(onset)
        elif kind == "response":
            responses.append(onset)

    if not probes:
        raise ValueError(f"{path}: missing first-question markers")
    counts = Counter(
        bisect_left(responses, end) - bisect_right(responses, start)
        for start, end in zip(probes, probes[1:])
    )
    terminal_start = probes[-1]
    if any(count > 3 for count in counts):
        raise ValueError(f"{path}: complete window has more than three response rows")
    return {
        "participant_id": participant,
        "group": participants[participant],
        "session_id": session,
        "event_file": path.as_posix(),
        "event_rows": sum(event_types.values()),
        "first_question_rows": len(probes),
        "response_rows": len(responses),
        "other_event_rows": sum(event_types.values()) - len(probes) - len(responses),
        "responses_before_first_probe": bisect_left(responses, probes[0]),
        "complete_windows": len(probes) - 1,
        "complete_with_response": len(probes) - 1 - counts[0],
        "complete_zero_responses": counts[0],
        "complete_one_response": counts[1],
        "complete_two_responses": counts[2],
        "complete_three_responses": counts[3],
        "terminal_response_rows": len(responses) - bisect_right(responses, terminal_start),
        "terminal_possible_censoring": "yes",
        "terminal_first_question_onset_s": seconds(terminal_start),
        "last_event_onset_s": seconds(previous_onset),
        "eeg_recording_duration_s": seconds(recording_end),
        "terminal_to_last_event_s": seconds(previous_onset - terminal_start),
        "terminal_to_eeg_end_s": seconds(recording_end - terminal_start),
    }


def replay(root):
    revision = subprocess.check_output(
        ["git", "-C", str(root), "rev-parse", "HEAD"], text=True, stderr=subprocess.PIPE
    ).strip()
    if revision != REVISION:
        raise ValueError(f"expected ds001787 v1.1.1 revision {REVISION}, found {revision}")

    metadata = {}
    for name, digest in METADATA.items():
        metadata[name] = (root / name).read_bytes()
        check_digest(sha256(metadata[name]).hexdigest(), digest, name)
    participants = {
        row["participant_id"]: row["group"] for row in read_tsv(metadata["participants.tsv"])
    }
    event_paths = [
        path.relative_to(root)
        for path in root.glob("sub-*/ses-*/eeg/*_task-meditation_events.tsv")
    ]
    coverage = Counter(path.parts[1] for path in event_paths)
    if coverage != {"ses-01": 24, "ses-02": 15, "ses-03": 1} or {
        path.parts[0] for path in event_paths
    } != participants.keys():
        raise ValueError("expected all 40 event tables and all 24 registered participants")
    sidecar_paths = {
        path: path.with_name(path.name.removesuffix("_events.tsv") + "_eeg.json")
        for path in event_paths
    }
    events = read_manifest(root, event_paths, EVENT_MANIFEST, "event file manifest")
    sidecars = read_manifest(root, sidecar_paths.values(), EEG_SIDECAR_MANIFEST, "EEG sidecar manifest")
    return [
        summarize_session(path, data, sidecars[sidecar_paths[path]], participants)
        for path, data in events.items()
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dataset", type=Path, help="local Git checkout of ds001787 v1.1.1")
    args = parser.parse_args()
    try:
        rows = replay(args.dataset)
    except (OSError, ValueError, InvalidOperation, subprocess.CalledProcessError) as error:
        parser.exit(1, f"error: {error}\n")
    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()
