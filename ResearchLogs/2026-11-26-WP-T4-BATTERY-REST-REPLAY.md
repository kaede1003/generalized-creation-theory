# 目标 4 · 实际静置步骤与后态读出的区别

从 `f7da8e7` 接续。重置收缩定理所需的实际后态要独立核验。本包用新的公开电池记录分开检查程序标记、实际电流和末端读数，核对能否从相同的操作标签判为相同状态。[真实重置重叠界](2026-11-26-WP-T4-AUDITED-RESET-OVERLAP.md)

## 来源和固定口径

作者资料注明用于模型验证的 2013 Nissan Leaf 电池单体数据来自 ORNL 的脉冲功率表征。固定公开提交 `34752e72792dfeeb703d483b3c1469e4ae517c46` 的 `cell-low-current-hppc-25c-2.csv`，字节长 877,627，SHA-256 为 `8b4135978f150d465dbd5b83f55f7235b8fbd0c39a91fa9033a65c11622f6bf1`。作者加载脚本说明短脉冲和短静置以不同荷电状态为背景。在读取电压、电流前锁定用控制事件和时间定窗，随后按预定近零电流范围复核。[来源](https://github.com/batterysim/equiv-circ-model/blob/34752e72792dfeeb703d483b3c1469e4ae517c46/README.md) · [作者分段规则](https://github.com/batterysim/equiv-circ-model/blob/34752e72792dfeeb703d483b3c1469e4ae517c46/ecm/cell_hppc_data.py#L54-L103) · [固定表](https://raw.githubusercontent.com/batterysim/equiv-circ-model/34752e72792dfeeb703d483b3c1469e4ae517c46/examples/data/cell-low-current-hppc-25c-2.csv)

保留原顺序、全体 `Exclude` 字段与原时标。连续 `Mode=REST` 且同一 Step 才合为一段。用于电压早晚比较的段总时长至少 30 秒，整段电流和电压均有限，电流读数绝对值不大于 0.05 A，前后各 10 秒窗口均至少有两条记录。控制 Step 7 与 Step 10 用已独立检查的程序标签分列，任何符合的其他段也须纳入。该定义是档案内的分析口径。

## 复算结果

共 13,248 行，记录时标严格递增，`Exclude` 全为 `No`，`Data` 有 50 个 `S` 和 1 个 `Q`。从控制标签切出 20 段静置。全部静置行电流读数均通过预设近零范围。十段 Step 7 有开始 1 秒到终止 40 秒的 40 条读数，紧随记录的 `DCHG` 步骤，原始首末差为 39 秒。它们都覆盖早晚 10 秒窗口。其余九段 Step 10、一段 Step 5 因窗口采样少于两条而未算电压差。

十段 Step 7 的末 10 秒电压中位数比首 10 秒依档案顺序分别高 13、10、11、8、9、9、8、8、9、10 毫伏，中位差 9 毫伏。控制标记及实读电流可复核，电压读出也显示同一静置段内仍在变化。不同段的荷电背景、内部状态、温度和独立测量校准未完全取得。本次复算只描述静置记录，不能给出真实后态的共同分布，也不能据加入电流阈值计算随机重置协议的收缩率。

正式校准还需随机分配或可审计的已知重置模式、完整真实初态和足够辨识后态的独立读出。若只给部分粗读数，下一数学包将用独立探测读出约束真实后态的可行集合。

## 复算

把下段保存为 `verify_battery_rest.py`。用固定原始档案和 Python 3 标准库即可验证。片段日志中列出所有静置段的选择结果。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/batterysim/equiv-circ-model/34752e72792dfeeb703d483b3c1469e4ae517c46/examples/data/cell-low-current-hppc-25c-2.csv' -o battery.csv
python3 -E verify_battery_rest.py battery.csv
~~~

~~~python
import csv
from collections import Counter
from decimal import Decimal, InvalidOperation
from hashlib import sha256
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
assert sha256(path.read_bytes()).hexdigest() == "8b4135978f150d465dbd5b83f55f7235b8fbd0c39a91fa9033a65c11622f6bf1"

def number(raw):
    try:
        result = Decimal(raw.strip())
    except InvalidOperation:
        return None
    return result if result.is_finite() else None

rows = []
with path.open(newline="") as fh:
    reader = csv.reader(fh)
    header = next(reader)
    keys = ("Time(s)", "Step", "Mode", "Current(A)", "Voltage(V)", "Exclude", "Data", "StepTime(s)")
    cols = [header.index(key) for key in keys]
    for row in reader:
        assert len(row) == len(header)
        t, step, mode, amp, volts, exclude, flag, local_time = (row[i].strip() for i in cols)
        rows.append((number(t), step, mode.upper(), number(amp), number(volts), exclude, flag, number(local_time)))

assert len(rows) == 13248
assert all(a[0] is not None and b[0] is not None and a[0] < b[0] for a, b in zip(rows, rows[1:]))
print("Exclude and event record flags:", Counter(row[5] for row in rows), Counter(row[6] for row in rows))
spans = []
for index, row in enumerate(rows):
    if row[2] != "REST":
        continue
    if spans and spans[-1][-1] == index - 1 and rows[index - 1][1] == row[1] and rows[index - 1][0] < row[0]:
        spans[-1].append(index)
    else:
        spans.append([index])

eligible, rejected, phase = [], Counter(), Counter()
for group in spans:
    segment = [rows[index] for index in group]
    start, end = segment[0][0], segment[-1][0]
    step = segment[0][1]
    predecessor = rows[group[0]-1][2] if group[0] else "-"
    zero = sum(row[3] is not None and abs(row[3]) <= Decimal("0.05") for row in segment)
    phase[step] += 1
    if step == "7":
        assert [row[7] for row in segment] == list(range(1, 41))
    result = None
    if end - start < 30:
        rejected["duration under 30 seconds"] += 1
    elif any(row[3] is None or row[4] is None for row in segment):
        rejected["incomplete current or voltage"] += 1
    elif zero != len(segment):
        rejected["sample outside near-zero current"] += 1
    else:
        early = [row[4] for row in segment if row[0] - start <= 10]
        late = [row[4] for row in segment if end - row[0] <= 10]
        if min(len(early), len(late)) < 2:
            rejected["window coverage"] += 1
        else:
            result = (median(late) - median(early)) * 1000
            eligible.append((step, result))
    print("Rest", step, "previous", predecessor, "span s", end - start,
          "near-zero rows", zero, "/", len(segment), "median shift mV", result)

print("All rest phases:", dict(phase))
print("Eligible, rejected:", len(eligible), dict(rejected))
for step in sorted({step for step, _ in eligible}):
    shifts = [value for phase_id, value in eligible if phase_id == step]
    print("Phase", step, "n,min,median,max shift mV:",
          len(shifts), min(shifts), median(shifts), max(shifts))

assert phase == {"5": 1, "7": 10, "10": 9}
assert rejected == {"window coverage": 10} and all(step == "7" for step, _ in eligible)
assert [shift for _, shift in eligible] == [13, 10, 11, 8, 9, 9, 8, 8, 9, 10]
~~~

在读取测量值前锁定的文本 SHA-256 为 `3f224e771d8bc0c4acb261f3dba756b663c82316393e04785c3a0cecbe7395fb`。

~~~text
Descriptive replay of fixed batterysim/equiv-circ-model commit 34752e72792dfeeb703d483b3c1469e4ae517c46, cell-low-current-hppc-25c-2.csv SHA256 8b4135978f150d465dbd5b83f55f7235b8fbd0c39a91fa9033a65c11622f6bf1. Preserve full rows and report Exclude flags as recorded. Count contiguous runs whose Mode (trimmed case-insensitive) is exactly Rest, splitting on missing/nonmonotone time or a recorded Step change. Predeclare a near-zero actual-current threshold of 0.05 A; report coverage in each rest. A rest is eligible for descriptive voltage shift if it spans at least 30 s, has complete finite current and voltage at all its rows, all current magnitudes <=0.05 A, and at least two records in each first/last 10-second window. Compute early/late median terminal voltage within every eligible run; report exclusions, shifts and preceding recorded Mode without selecting on voltage. No claim about actual hidden-state reset, common preparation, or causal effects; elapsed time and observed voltage describe ordinary record behavior only.
Before decoding numeric outputs, also report Step 7 and Step 10 separately as phases, using only the independently inspected controller metadata to define those groups. Retain all other eligible rest steps in the audit.
~~~
