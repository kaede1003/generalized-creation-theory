#!/usr/bin/env python3
"""Exact total-variation and output-gap bounds for two normalized probability boxes."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
import sys


def transcript_bounds(arms, exception_caps=(0, 0)):
    """Each arm provides [lower, upper], with one entry per ordered transcript cell."""
    if len(arms) != 2:
        raise ValueError("Provide exactly two arms.")
    decoded = []
    for arm in arms:
        if not isinstance(arm, (list, tuple)) or len(arm) != 2:
            raise ValueError("Each arm provides lower and upper probability rows.")
        if any(not isinstance(row, (list, tuple)) or any(isinstance(v, bool) for v in row)
               for row in arm):
            raise ValueError("Probability rows must be sequences of numbers or fractions.")
        lower, upper = (tuple(Fraction(value) for value in row) for row in arm)
        if not lower or len(lower) != len(upper) or not sum(lower) <= 1 <= sum(upper):
            raise ValueError("Each arm needs a nonempty normalized probability box.")
        if any(not 0 <= lo <= hi <= 1 for lo, hi in zip(lower, upper)):
            raise ValueError("Each cell requires 0 <= lower <= upper <= 1.")
        decoded.append((lower, upper))
    (low0, high0), (low1, high1) = decoded
    if len(low0) != len(low1):
        raise ValueError("Both arms must use the same cells.")
    e0, e1 = map(Fraction, exception_caps)
    if not (0 <= e0 <= 1 and 0 <= e1 <= 1):
        raise ValueError("Exception caps must lie between zero and one.")

    minimum = max(
        sum(max(0, lo - hi) for lo, hi in zip(low1, high0)),
        sum(max(0, lo - hi) for lo, hi in zip(low0, high1)),
        sum(max(a, b) for a, b in zip(low0, low1)) - 1,
        1 - sum(min(a, b) for a, b in zip(high0, high1)),
    )
    maximum = output_bound = Fraction(0)
    total_high0, total_low1 = sum(high0), sum(low1)
    for size in range(len(low0) + 1):
        for event in combinations(range(len(low0)), size):
            min_arm0 = max(sum(low0[i] for i in event),
                           1 - total_high0 + sum(high0[i] for i in event))
            max_arm1 = min(sum(high1[i] for i in event),
                           1 - total_low1 + sum(low1[i] for i in event))
            maximum = max(maximum, max_arm1 - min_arm0)
            output_bound = max(output_bound, 1 - max(0, 1 - max_arm1 - e1) - max(0, min_arm0 - e0))
    return {
        "minimum_total_variation": minimum,
        "maximum_total_variation": maximum,
        "maximum_output_gap_with_exceptions": output_bound,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boxes", type=argparse.FileType("r"), nargs="?", default=sys.stdin,
                        help="JSON array of two [lower, upper] arms, or stdin")
    parser.add_argument("--exceptions", nargs=2, default=(0, 0), metavar=("E0", "E1"),
                        help="upper bounds on unmatched exceptions in each arm")
    args = parser.parse_args()
    try:
        data = json.load(args.boxes, parse_float=Fraction)
        if not isinstance(data, list):
            raise ValueError("Expected a JSON array of arms.")
        bounds = transcript_bounds(data, args.exceptions)
    except (TypeError, ValueError, ZeroDivisionError, OverflowError) as failure:
        parser.error(str(failure))
    print(json.dumps({key: str(value) for key, value in bounds.items()}))


if __name__ == "__main__":
    main()
