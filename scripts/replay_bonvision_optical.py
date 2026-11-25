#!/usr/bin/env python3
"""Replay optical timing from the author-archived BonVision benchmark."""

import argparse
import csv
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
from statistics import median
from subprocess import check_output


REVISION = "7205c04aa8fcba1075e9c9991ac117bd25e92639"
MANIFEST = "28092c73309e00981bdedce3c1abe463d8feb24e30803c7bccd8d47e5c25fd17"
DATA_FOLDER = Path("benchmarks/fps/acquisition/data")
CONFIGURATIONS = (("BonVision", 50), ("BonVision144Hz", 20))


def verified_files(root):
    revision = check_output(
        ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != REVISION:
        raise ValueError(f"Expected benchmark revision {REVISION}, got {revision}")
    folders = {
        folder: sorted((root / DATA_FOLDER / folder).glob("*.csv"))
        for folder, _ in CONFIGURATIONS
    }
    manifest = sha256()
    for path in sorted(path for files in folders.values() for path in files):
        relative = path.relative_to(root).as_posix()
        digest = sha256(path.read_bytes()).hexdigest()
        manifest.update(f"{digest}  {relative}\n".encode("ascii"))
    if manifest.hexdigest() != MANIFEST:
        raise ValueError("Benchmark CSV manifest does not match the pinned data")
    return folders


def replay_folder(paths, threshold):
    samples = rises = segments = largest_delta = 0
    intervals = []
    for path in paths:
        previous_level = previous_time = previous_rise = None
        previous_above = False
        with path.open(newline="") as stream:
            rows = csv.reader(stream)
            if next(rows) != ["Command", "RegisterAddress", "Timestamp", "DataElement0"]:
                raise ValueError(f"Unexpected header in {path.name}")
            for row in rows:
                _, register, timestamp, value = row[:4]
                time, level = Decimal(timestamp), int(value)
                if register != "44" or (previous_time is not None and time <= previous_time):
                    raise ValueError(f"Unexpected optical register or time in {path.name}")
                samples += 1
                delta = 0 if previous_level is None else level - previous_level
                largest_delta = max(largest_delta, delta)
                above = delta > threshold
                if above and not previous_above:
                    rises += 1
                    if previous_rise is None or time - previous_rise > Decimal("1.5"):
                        segments += 1
                    else:
                        # The flicker marker has two displayed frames per full rise interval.
                        intervals.append((time - previous_rise) * 500)
                    previous_rise = time
                previous_level, previous_time, previous_above = level, time, above
    typical = format(median(intervals), "f") if intervals else "undefined"
    print(
        f"files={len(paths)} samples={samples} rises={rises} segments={segments} "
        f"intervals={len(intervals)} largest_delta={largest_delta} median_half_rise_ms={typical}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("benchmark_checkout", type=Path)
    args = parser.parse_args()
    folders = verified_files(args.benchmark_checkout.resolve())
    print(f"Verified CSV manifest {MANIFEST}")
    for folder, threshold in CONFIGURATIONS:
        print(f"{folder} (strict threshold {threshold})")
        replay_folder(folders[folder], threshold)


if __name__ == "__main__":
    main()
