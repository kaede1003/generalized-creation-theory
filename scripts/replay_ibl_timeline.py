#!/usr/bin/env python3
"""Export one row per trial from the pinned IBL raw fixture."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import BytesIO
import json
from math import isfinite
from pathlib import Path, PureWindowsPath
import sys
from zipfile import ZipFile


ARCHIVE_SHA256 = "be58016dbef2344a864b82c715473dabcbe558b43455930c57d04d06aee53983"
MEMBER_SHA256 = "af3ce77aa72961b99ecb6c8c9f8cba8be846d8d84b33d82764275e84adc67b7d"
MEMBER = "online_plots.jsonable"


def checked_data(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("archive SHA-256 mismatch")
    with ZipFile(BytesIO(raw)) as archive:
        data = archive.read(MEMBER)
    if sha256(data).hexdigest() != MEMBER_SHA256:
        raise ValueError(f"{MEMBER} SHA-256 mismatch")
    return data


def trial_row(trial):
    behavior = trial["behavior_data"]
    bpod_zero = behavior["Bpod start timestamp"]
    trial_origin = behavior["Trial start timestamp"]
    states = behavior["States timestamps"]
    events = behavior["Events timestamps"]
    stim_on, stim_off = states["stim_on"][0]
    close_start, close_exit = states["closed_loop"][0]

    # Apply window tests to the raw trial-local clock before formatting.
    def bpod_seconds(time):
        if time is None:
            return ""
        return f"{time + trial_origin - bpod_zero:.6f}"

    display_events = sorted(
        (time, channel)
        for channel in ("BNC1High", "BNC1Low")
        for time in events.get(channel, [])
        if stim_on < time
    )
    first_bnc1_time, first_bnc1_channel = next(iter(display_events), (None, ""))
    sync_time, sync_channel = next(
        ((time, channel) for time, channel in display_events if time < close_start),
        (None, ""),
    )
    threshold_map = trial["threshold_events_dict"]
    wheel_events = [
        (time, degrees, threshold_map[str(degrees)])
        for degrees in (-35, 35)
        for time in events.get(threshold_map[str(degrees)], [])
    ]
    closed_loop_wheel = [
        (time, degrees, channel)
        for time, degrees, channel in wheel_events
        if close_start <= time <= close_exit
    ]
    wheel_time, wheel_degrees, wheel_channel = min(
        closed_loop_wheel, default=(None, "", "")
    )
    feedback_time, feedback_branch, feedback_exit = min(
        (
            (entry, branch, exit_time)
            for branch in ("reward", "error", "no_go")
            for entry, exit_time in states[branch]
            if isfinite(entry) and entry >= close_exit
        ),
        default=(None, "", None),
    )
    # The raw path is Windows-style and ends with the collection and filename.
    session = "/".join(PureWindowsPath(trial["data_file_path"]).parts[-5:-2])
    return {
        "session": session,
        "trial_num": trial["trial_num"],
        "context_block": trial["block_num"],
        "context_block_trial": trial["block_trial_num"],
        "context_probability_left": trial["stim_probability_left"],
        "requested_position_deg": trial["position"],
        "requested_contrast": trial["contrast"],
        "trial_start_bpod_s": bpod_seconds(0),
        "stim_on_entry_bpod_s": bpod_seconds(stim_on),
        "stim_on_exit_bpod_s": bpod_seconds(stim_off),
        "first_bnc1_after_stim_on_bpod_s": bpod_seconds(first_bnc1_time),
        "first_bnc1_after_stim_on_channel": first_bnc1_channel,
        "display_sync_bpod_s": bpod_seconds(sync_time),
        "display_sync_channel": sync_channel,
        "closed_loop_start_bpod_s": bpod_seconds(close_start),
        "closed_loop_exit_bpod_s": bpod_seconds(close_exit),
        "tup_at_closed_loop_exit_bpod_s": bpod_seconds(
            close_exit if close_exit in events.get("Tup", []) else None
        ),
        "wheel_threshold_events_in_trial": len(wheel_events),
        "wheel_threshold_bpod_s": bpod_seconds(wheel_time),
        "wheel_threshold_deg": wheel_degrees,
        "wheel_threshold_channel": wheel_channel,
        "wheel_at_closed_loop_exit": int(
            bool(closed_loop_wheel) and all(time == close_exit for time, _, _ in closed_loop_wheel)
        ),
        "feedback_entry_bpod_s": bpod_seconds(feedback_time),
        "feedback_exit_bpod_s": bpod_seconds(feedback_exit),
        "feedback_branch": feedback_branch,
        "display_sync_missing": int(sync_time is None),
        "wheel_threshold_missing": int(wheel_time is None),
        "feedback_state_missing": int(feedback_time is None),
        "grating_readout_missing": 1,
        "feedback_delivery_readout_missing": 1,
        "joint_coverage": int(None not in (sync_time, wheel_time, feedback_time)),
    }


def summarize(rows):
    return {
        "sessions": len({row["session"] for row in rows}),
        "coverage": {
            "rows": len(rows),
            "feedback_after_close": sum(1 - row["feedback_state_missing"] for row in rows),
            "wheel_in_closed_loop": sum(1 - row["wheel_threshold_missing"] for row in rows),
            "wheel_at_exit": sum(row["wheel_at_closed_loop_exit"] for row in rows),
            "display_sync_before_close": sum(1 - row["display_sync_missing"] for row in rows),
            "joint_coverage": sum(row["joint_coverage"] for row in rows),
        },
        "feedback_branches": Counter(row["feedback_branch"] for row in rows),
        "incomplete_trials": [row["trial_num"] for row in rows if not row["joint_coverage"]],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="pinned iblrig raw ZIP")
    parser.add_argument("--summary", action="store_true", help="also write JSON counts to stderr")
    args = parser.parse_args()
    try:
        data = checked_data(args.archive)
    except (OSError, ValueError) as error:
        parser.error(str(error))

    rows = [trial_row(json.loads(line)) for line in data.splitlines()]
    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    if args.summary:
        print(json.dumps(summarize(rows), sort_keys=True), file=sys.stderr)


if __name__ == "__main__":
    main()
