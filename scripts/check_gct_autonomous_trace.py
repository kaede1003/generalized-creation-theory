#!/usr/bin/env python3
"""Find the smallest deterministic autonomous clock matching a finite trace."""

import argparse
from decimal import Decimal, DecimalException
import json
from pathlib import Path


def minimum_lasso(trace):
    """Return (state count, transient length, period) for a nonempty prefix."""
    length = len(trace)
    best = (length, 0, length)
    for period in range(1, length + 1):
        transient = max(
            (time + 1 for time in range(length - period)
             if trace[time] != trace[time + period]),
            default=0,
        )
        best = min(best, (transient + period, transient, period))
    return best


def record_value(value):
    if isinstance(value, bool):
        return ("boolean", value)
    if isinstance(value, list):
        return ("array", tuple(record_value(item) for item in value))
    if isinstance(value, dict):
        return ("object", tuple((key, record_value(item)) for key, item in sorted(value.items())))
    return value


def reject_constant(token):
    raise ValueError(f"Non-JSON number: {token}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path, help="JSON array of actual_input/output records")
    parser.add_argument("--max-states", type=int, help="Proposed upper bound on states")
    args = parser.parse_args()
    if args.max_states is not None and args.max_states < 1:
        parser.error("--max-states must be positive")
    try:
        records = json.loads(
            args.trace.read_text(encoding="utf-8"),
            parse_int=Decimal,
            parse_float=Decimal,
            parse_constant=reject_constant,
        )
        if not isinstance(records, list) or not records:
            raise ValueError("Expected a nonempty JSON array")
        trace = [
            (record_value(record["actual_input"]), record_value(record["output"]))
            for record in records
        ]
    except (OSError, ValueError, TypeError, KeyError, DecimalException) as error:
        parser.error(str(error))
    count, transient, period = minimum_lasso(trace)
    report = {
        "observations": len(trace),
        "minimum_states": count,
        "transient": transient,
        "period": period,
    }
    if args.max_states is not None:
        report["max_states"] = args.max_states
        report["compatible"] = count <= args.max_states
    print(json.dumps(report))


if __name__ == "__main__":
    main()
