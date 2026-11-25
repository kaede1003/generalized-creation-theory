#!/usr/bin/env python3
"""Replay the archived Utrecht course experiment on recall and later practice."""

import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import io
from math import sqrt
from pathlib import Path
from statistics import mean, quantiles, stdev


SOURCE = (
    "https://raw.githubusercontent.com/omcandido/test_bem/"
    "af17022682da2fd2c851cfd5083157558431fdb3"
)
RESULTS_SHA256 = "3e0d50f679874a3164dbc55320e180830a8af7c55498a0cf036fceae0ec0385b"
WORDS_SHA256 = "aed042d63cdfc30afe5776cd0774ba7267478314aace81e2fd33b21a3f19a315"
WORDS_PER_ARM = 24

# Column positions in the pinned PCIbex results.csv export.
RECEPTION = 0
TRIAL_ORDER = 3
LABEL = 5
ELEMENT = 8
PARAMETER = 9
VALUE = 10
TARGETS = 12


def read_verified(path, digest, label):
    content = path.read_bytes()
    if sha256(content).hexdigest() != digest:
        raise ValueError(f"{label} SHA-256 mismatch")
    return content.decode("utf-8")


def one_edit_apart(first, second):
    """Match a single insertion, deletion, or substitution as in R's adist."""
    if len(first) == len(second):
        return sum(a != b for a, b in zip(first, second)) == 1
    shorter, longer = sorted((first, second), key=len)
    if len(longer) - len(shorter) != 1:
        return False
    mismatch = next(
        (index for index, (a, b) in enumerate(zip(shorter, longer)) if a != b),
        len(shorter),
    )
    return shorter[mismatch:] == longer[mismatch + 1 :]


def recalled_word(raw_word, vocabulary):
    word = raw_word.lower().strip()
    if word in vocabulary or not word:
        return word
    matches = [candidate for candidate in vocabulary if one_edit_apart(word, candidate)]
    return matches[0] if len(matches) == 1 else ""


def participant_scores(results, vocabulary):
    # The authors reconstruct a participant session from its reception time.
    sessions = defaultdict(list)
    rows = csv.reader(line for line in results.splitlines() if line and not line.startswith("#"))
    for row in rows:
        sessions[row[RECEPTION]].append(row)
    if len(sessions) != 43:
        raise ValueError("expected 43 participant sessions")

    scores = []
    for events in sessions.values():
        starts = defaultdict(list)
        for event in events:
            if event[PARAMETER] == "_Trial_" and event[VALUE] == "Start":
                starts[event[LABEL]].append(event)
        required_trials = ("welcome", "recall-trial", "show-foods-words-trial")
        if any(len(starts[trial]) != 1 for trial in required_trials):
            raise ValueError("each session needs one welcome, recall, and first practice start")
        welcome, recall, practice = (starts[trial][0] for trial in required_trials)
        if not int(welcome[TRIAL_ORDER]) < int(recall[TRIAL_ORDER]) < int(practice[TRIAL_ORDER]):
            raise ValueError("expected welcome, recall, and practice in that order")

        target_words = set(welcome[TARGETS].split())
        categories = Counter(vocabulary[word] for word in target_words)
        if sorted(categories.values()) != [6, 6, 6, 6]:
            raise ValueError("expected six assigned practice words in each of four categories")
        recalled = {
            recalled_word(event[VALUE], vocabulary)
            for event in events
            if event[ELEMENT] == "recall"
        }
        recalled.discard("")
        scores.append((len(recalled & target_words), len(recalled - target_words)))
    return scores


def print_summary(label, scores):
    participants = len(scores)
    opportunities = participants * WORDS_PER_ARM
    target_count = sum(target for target, _ in scores)
    control_count = sum(control for _, control in scores)
    weighted = [(target - control) * (target + control) for target, control in scores]
    mean_dr_percent = 100 * mean(weighted) / WORDS_PER_ARM**2
    t_statistic = mean(weighted) / (stdev(weighted) / sqrt(participants))
    print(
        f"{label} participants={participants}, target={target_count}/{opportunities}, "
        f"control={control_count}/{opportunities}, mean weighted DR={mean_dr_percent:.10f}%, "
        f"t({participants - 1})={t_statistic:.10f}"
    )


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "Provide local copies of the pinned inputs. The replay checks their SHA-256 hashes.\n"
            f"  results: {SOURCE}/analysis/results.csv\n"
            f"  words:   {SOURCE}/analysis/words.csv\n"
            f"  report:  {SOURCE}/Report.pdf\n"
            f"  design:  {SOURCE}/data_includes/main.js"
        ),
    )
    parser.add_argument("results_csv", type=Path, help="pinned PCIbex results.csv")
    parser.add_argument("words_csv", type=Path, help="pinned semicolon-delimited words.csv")
    args = parser.parse_args()

    try:
        results = read_verified(args.results_csv, RESULTS_SHA256, "results CSV")
        words = read_verified(args.words_csv, WORDS_SHA256, "word list")
        vocabulary = {
            row["word"]: row["category"]
            for row in csv.DictReader(io.StringIO(words), delimiter=";")
        }
        if sorted(Counter(vocabulary.values()).values()) != [12, 12, 12, 12]:
            raise ValueError("expected twelve vocabulary words in each of four categories")
        scores = participant_scores(results, vocabulary)
        total_recalled = [target + control for target, control in scores]
        # R's default IQR uses the inclusive sample quantiles. The authors
        # centered their exclusion interval on the mean rather than Q1 and Q3.
        first_quartile, _, third_quartile = quantiles(total_recalled, method="inclusive")
        half_width = 1.5 * (third_quartile - first_quartile)
        lower = mean(total_recalled) - half_width
        upper = mean(total_recalled) + half_width
        retained = [score for score in scores if lower < sum(score) < upper]
        if len(retained) != 40:
            raise ValueError("expected 40 participant sessions after the authors' exclusions")
    except (OSError, ValueError) as error:
        parser.exit(1, f"error: {error}\n")

    print("The welcome log records the assignment before recall. Practice begins after recall.")
    print("The course report describes target selection after recall.")
    print(f"Authors' exclusion bounds for total recall: ({lower:.10f}, {upper:.10f})")
    print_summary("Authors' exclusion rule", retained)
    print_summary("All sessions", scores)


if __name__ == "__main__":
    main()
