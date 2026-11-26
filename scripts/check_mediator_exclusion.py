#!/usr/bin/env python3
"""Compute the minimum exclusion-violating mass compatible with binary arm tables."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
import sys


CELLS = tuple(product(range(2), repeat=2))
# Each pair gives the output assigned by a response function at M=0 and M=1.
RESPONSE_GRAPHS = tuple(frozenset(((0, a), (1, b))) for a, b in CELLS)


def sharp_exception(arms):
    """Return exact minimum violation mass and one optimal set of clean type weights.

    Supply one normalized row per arm, in (M,Y) order 00, 01, 10, 11.
    The four returned weights index the response functions 00, 01, 10, 11.
    """
    return sharp_exception_intervals((arm, arm) for arm in arms)


def probability_row(row, width=4):
    if not isinstance(row, (list, tuple)) or len(row) != width or any(
        isinstance(mass, bool) for mass in row
    ):
        raise ValueError(f"Expected a row of {width} probabilities.")
    return tuple(Fraction(mass) for mass in row)


def sharp_exception_intervals(arms):
    """Return the sharp best case over normalized tables within each arm's bounds.

    Each arm supplies a lower and upper row in (M,Y) order 00, 01, 10, 11.
    """
    bounds = [(probability_row(lo), probability_row(hi)) for lo, hi in arms]
    if not bounds or any(
        not sum(lo) <= 1 <= sum(hi) or
        any(not 0 <= left <= right <= 1 for left, right in zip(lo, hi))
        for lo, hi in bounds
    ):
        raise ValueError("Each arm must admit a normalized probability row within its bounds.")

    def capacity(neighborhood):
        columns = [index for index, cell in enumerate(CELLS) if cell in neighborhood]
        outside = [index for index, cell in enumerate(CELLS) if cell not in neighborhood]
        return min(
            min(sum(hi[index] for index in columns), 1 - sum(lo[index] for index in outside))
            for lo, hi in bounds
        )

    return optimize_clean_weights(capacity)


def sharp_ambiguous_exception(arms):
    """Keep known outcomes and each reading's admissible set of mediator labels.

    Supply rows in order 00, 01, 10, 11, ?0, ?1. A question mark allows either
    mediator label. Every arm entry is a probability, including ambiguous cells.
    """
    observations = [probability_row(arm, width=6) for arm in arms]
    if not observations or any(min(arm) < 0 or sum(arm) != 1 for arm in observations):
        raise ValueError("Provide normalized nonnegative observation rows for at least one arm.")

    def capacity(neighborhood):
        columns = [index for index, cell in enumerate(CELLS) if cell in neighborhood]
        outcomes = {outlet for _, outlet in neighborhood}
        return min(sum(arm[index] for index in columns) + sum(arm[4 + y] for y in outcomes)
                   for arm in observations)

    return optimize_clean_weights(capacity)


def optimize_clean_weights(capacity):
    # Represent every upper constraint by a coefficient row and its capacity.
    constraints = [((1, 1, 1, 1), Fraction(1))]
    for size in range(1, 4):
        for types in combinations(range(4), size):
            neighborhood = frozenset.union(*(RESPONSE_GRAPHS[index] for index in types))
            if len(neighborhood) == len(CELLS):
                continue  # Already implied by nonnegativity and total mass at most one.
            constraints.append((tuple(int(index in types) for index in range(4)),
                                capacity(neighborhood)))
    for column in range(4):
        constraints.append((tuple(-int(index == column) for index in range(4)), Fraction(0)))

    best = (Fraction(0),) * 4
    best_mass = Fraction(0)
    for active in combinations(constraints, 4):
        weights = solve_active_constraints(active)
        if weights is None:
            continue
        total = sum(weights)
        if total > best_mass and all(
            sum(coefficient * mass for coefficient, mass in zip(coefficients, weights)) <= limit
            for coefficients, limit in constraints
        ):
            best, best_mass = weights, total
    return 1 - best_mass, best


def solve_active_constraints(active):
    """Solve four independent active equalities with rational Gaussian elimination."""
    matrix = [[*(Fraction(value) for value in coefficients), limit]
              for coefficients, limit in active]
    for column in range(4):
        pivot = next((row for row in range(column, 4) if matrix[row][column]), None)
        if pivot is None:
            return None
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        scale = matrix[column][column]
        matrix[column] = [entry / scale for entry in matrix[column]]
        for row in range(4):
            factor = matrix[row][column]
            if row != column and factor:
                matrix[row] = [a - factor * b for a, b in zip(matrix[row], matrix[column])]
    return tuple(row[-1] for row in matrix)


def reject_nonfinite(token):
    raise ValueError(f"Nonfinite probability: {token}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--intervals", dest="compute", action="store_const",
                       const=sharp_exception_intervals, help="read lower and upper rows per arm")
    modes.add_argument("--ambiguous", dest="compute", action="store_const",
                       const=sharp_ambiguous_exception, help="read six cells, with ?0 and ?1 last")
    parser.set_defaults(compute=sharp_exception)
    parser.add_argument("tables", type=argparse.FileType("r"), nargs="?", default=sys.stdin,
                        help="JSON array of four-cell probability rows, or stdin")
    args = parser.parse_args()
    try:
        arms = json.load(args.tables, parse_float=Fraction, parse_constant=reject_nonfinite)
        if not isinstance(arms, list):
            raise ValueError("Expected a JSON array of arms.")
        error, weights = args.compute(arms)
    except (TypeError, ValueError, ZeroDivisionError) as failure:
        parser.error(str(failure))
    print(json.dumps({
        "minimum_exclusion_violation": str(error),
        "clean_type_weights": [str(weight) for weight in weights],
    }))


if __name__ == "__main__":
    main()
