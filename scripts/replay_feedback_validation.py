#!/usr/bin/env python3
"""Replay fixed feedback controls with exact rational probabilities."""

from fractions import Fraction
from itertools import product


def proxy_true(specificity, sensitivity, actual_rate):
    return (1 - specificity) * (1 - actual_rate) + sensitivity * actual_rate


def endpoint_envelope(upward, downward, discrepancy):
    """Project the two true gap boxes to the observed endpoint contrast."""
    if discrepancy < 0:
        raise ValueError("discrepancy must be nonnegative")
    p_low, p_high = max(0, upward[0]), min(1, upward[1])
    q_low, q_high = max(0, downward[0]), min(1, downward[1])
    if p_low > p_high or q_low > q_high:
        return None
    return (
        max(-1, max(0, p_low + q_low - 1) - discrepancy),
        min(1, min(p_high, q_high) + discrepancy),
    )


def calibrated_controls():
    specificity, sensitivity = Fraction(4, 5), Fraction(9, 10)
    h0, h1 = Fraction(1, 5), Fraction(7, 10)
    setting_rates = (Fraction(1, 10), Fraction(9, 10))
    proxy_rates = tuple(
        proxy_true(specificity, sensitivity, h0 + actual * (h1 - h0))
        for actual in setting_rates
    )
    proxy_gap = proxy_rates[1] - proxy_rates[0]
    assert proxy_rates == (Fraction(3, 8), Fraction(131, 200))
    assert proxy_gap == Fraction(7, 25)
    assert proxy_gap == (specificity + sensitivity - 1) * (
        setting_rates[1] - setting_rates[0]
    ) * (h1 - h0)
    shifted_rates = tuple(rate - Fraction(1, 4) for rate in proxy_rates)
    assert shifted_rates[1] - shifted_rates[0] == proxy_gap
    assert shifted_rates[0] < 1 - specificity
    assert all(proxy_true(Fraction(3, 5), Fraction(2, 5), h) == Fraction(2, 5)
               for h in (0, h0, h1, 1))
    equal_rate = Fraction(1, 2)
    transported_gap = (proxy_true(Fraction(7, 10), sensitivity, equal_rate)
                       - proxy_true(sensitivity, sensitivity, equal_rate))
    assert transported_gap == Fraction(1, 10)

    # Only nonresponders get the requested treatment; the realized setting gap
    # is positive, but the realized response gap is zero.
    settings = []
    responses = []
    for requested in (0, 1):
        realized_by_type = {True: 0, False: requested}
        settings.append(Fraction(sum(realized_by_type.values()), 2))
        responses.append(Fraction(realized_by_type[True], 2))
    assert settings == [0, Fraction(1, 2)] and responses == [0, 0]

    envelope = endpoint_envelope(
        (Fraction(9, 20), Fraction(11, 20)),
        (Fraction(3, 4), Fraction(17, 20)),
        Fraction(1, 20),
    )
    assert envelope == (Fraction(3, 20), Fraction(3, 5))
    assert endpoint_envelope((Fraction(6, 5), 2), (0, 1), 0) is None
    assert endpoint_envelope((-1, 2), (-1, 2), 1) == (-1, 1)
    print("F2 proxy arms", *proxy_rates, "gap", proxy_gap)
    print("F2 arm-dependent calibration creates proxy gap", transported_gap, "at true gap 0")
    print("F2 model-dependent setting failures: true gap 1/2; proxy-free actual gap 0")
    print("F2 endpoint envelope", *envelope, "; empty and full-width controls passed")


def binary_mass(bit, rate):
    return rate if bit else 1 - rate


def joint_table(first_rate, next_rates, choose_input):
    """Enumerate first outcome, independent recording, and second outcome."""
    joint = dict.fromkeys(product((0, 1), repeat=2), Fraction(0))
    for first, recording, second in product((0, 1), repeat=3):
        input_bit = choose_input(first, recording)
        joint[first, second] += (
            binary_mass(first, first_rate)
            * binary_mass(recording, first_rate)
            * binary_mass(second, next_rates[input_bit])
        )
    assert sum(joint.values()) == 1
    return joint


def matched_controls():
    first_rate = Fraction(1, 2)
    next_rates = (Fraction(1, 10), Fraction(9, 10))
    live = joint_table(first_rate, next_rates, lambda first, recording: first)
    replay = joint_table(first_rate, next_rates, lambda first, recording: recording)
    assert tuple(live.values()) == (Fraction(9, 20), Fraction(1, 20),
                                    Fraction(1, 20), Fraction(9, 20))
    assert tuple(replay.values()) == (Fraction(1, 4),) * 4
    for table in (live, replay):
        assert sum(value for (first, _), value in table.items() if first) == first_rate
        assert sum(value for (_, second), value in table.items() if second) == first_rate
    difference = live[1, 1] - replay[1, 1]
    assert difference == first_rate * (1 - first_rate) * (next_rates[1] - next_rates[0])

    # Shared cause reproduces the live table. Independent overwrite of actual
    # input affects the routed mechanism, while the shared cause still acts.
    overwrite = joint_table(first_rate, next_rates, lambda first, recording: 0)
    assert overwrite[1, 1] == Fraction(1, 20)
    assert live[1, 1] == Fraction(9, 20)
    for first_rate, next_rates in ((0, next_rates), (1, next_rates),
                                    (first_rate, (Fraction(1, 3),) * 2)):
        assert joint_table(first_rate, next_rates, lambda first, recording: first) == (
            joint_table(first_rate, next_rates, lambda first, recording: recording)
        )
    print("F3 both-positive live/replay/difference", live[1, 1], replay[1, 1], difference)
    print("F3 both-positive under overwrite/unchanged common cause", overwrite[1, 1], live[1, 1])


if __name__ == "__main__":
    calibrated_controls()
    matched_controls()
