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
    arms = [tuple(Fraction(mass) for mass in arm) for arm in arms]
    if not arms or any(
        len(arm) != 4 or min(arm) < 0 or sum(arm) != 1 for arm in arms
    ):
        raise ValueError("Provide normalized nonnegative four-cell rows for at least one arm.")

    # Represent every upper constraint by a coefficient row and its capacity.
    constraints = [((1, 1, 1, 1), Fraction(1))]
    for size in range(1, 4):
        for types in combinations(range(4), size):
            neighborhood = frozenset.union(*(RESPONSE_GRAPHS[index] for index in types))
            if len(neighborhood) == len(CELLS):
                continue  # Already implied by nonnegativity and total mass at most one.
            columns = [index for index, cell in enumerate(CELLS) if cell in neighborhood]
            capacity = min(sum(arm[index] for index in columns) for arm in arms)
            constraints.append((tuple(int(index in types) for index in range(4)), capacity))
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
    parser.add_argument("tables", type=argparse.FileType("r"), nargs="?", default=sys.stdin,
                        help="JSON array of four-cell probability rows, or stdin")
    args = parser.parse_args()
    try:
        arms = json.load(args.tables, parse_float=Fraction, parse_constant=reject_nonfinite)
        if not isinstance(arms, list) or any(
            not isinstance(arm, list) or any(isinstance(mass, bool) for mass in arm)
            for arm in arms
        ):
            raise ValueError("Expected a JSON array of arrays of probabilities.")
        error, weights = sharp_exception(arms)
    except (TypeError, ValueError, ZeroDivisionError) as failure:
        parser.error(str(failure))
    print(json.dumps({
        "minimum_exclusion_violation": str(error),
        "clean_type_weights": [str(weight) for weight in weights],
    }))


if __name__ == "__main__":
    main()
