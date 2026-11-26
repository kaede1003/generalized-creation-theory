# 目标 3 · 独立传感器的切点与覆盖校准

从 `b18e85b` 接续。选取新的真实装置记录，检验上一包的切点容差和分配覆盖能否从公开档案复验。Abella 的 IQS Tracer 档案提供命令角度、里程计报告角度和独立相机测得的同次转角。先固定绝对转角口径、切点 \(90^\circ\) 和示例容差 \(5^\circ\)，再读数。此时相机为独立参照，两个测量都是同一个物理转角。试验可以核验测量误差，缺少另一个后续输出 \(Y\)。[校准判据](2026-11-26-WP-T3-CALIBRATED-AMBIGUITY.md) · [装置与数据说明](https://github.com/Narcis-Abella/tracer-odom-calibration/blob/9b25bf82fa11049af163455163b736a1b333a6ec/README.md#L72-L116)

## 归档与同步复验

固定提交 `9b25bf82fa11049af163455163b736a1b333a6ec`。ROS 的行程记录包含 108 次运行和开始、结束同步标记。里程计用 CAN 报告的角速度作积分。相机测量采用底盘标记和棋盘格校准。原始相机运行表有 78 行，同步候选表有 32 行。作者合并程序使用前后同步标记定偏移，按 ROS 时标与相机结束时标的接近程度配对。它容许 ROS 时标出现在相机区间开始前两秒到结束后三秒。独立实现以固定文件复算配对，两个偏移相差 \(-0.0835731\) 秒，使用开始标记的偏移。复得全部发布的 78 行，恰好分别采用 78 个不同的相机区间。该偏移差本身只核对两个标记间的漂移。[ROS 表](https://github.com/Narcis-Abella/tracer-odom-calibration/blob/9b25bf82fa11049af163455163b736a1b333a6ec/data/resultados_20260317.csv) · [相机表](https://github.com/Narcis-Abella/tracer-odom-calibration/blob/9b25bf82fa11049af163455163b736a1b333a6ec/data/aruco_iters.csv) · [同步候选](https://github.com/Narcis-Abella/tracer-odom-calibration/blob/9b25bf82fa11049af163455163b736a1b333a6ec/data/aruco_iters_sync.csv) · [合并规则](https://github.com/Narcis-Abella/tracer-odom-calibration/blob/9b25bf82fa11049af163455163b736a1b333a6ec/scripts/merge_calibration.py#L38-L115)

108 个命令中，每种 \(90^\circ,180^\circ,360^\circ\) 各 36 个。缺失集中在切点对应的命令档。30 个未能配对的命令全部为 \(90^\circ\)，只配对该档的 6 个。故不能用全体匹配组的较低标签冲突率推断所有发出命令，该档的测量误差仍要补齐独立读数才能估计。[发布的合并表](https://github.com/Narcis-Abella/tracer-odom-calibration/blob/9b25bf82fa11049af163455163b736a1b333a6ec/data/merged_20260317.csv)

## 预设切点的试验结果

令 \(R\) 为里程计转角绝对值，\(V\) 为相机转角绝对值。若直接用 \(R\ge 90^\circ\) 取标签，出现 3 次与相机标签不同。允许集合把 \(85^\circ\le R<95^\circ\) 的 6 行保留为模糊，覆盖这 3 次差异。78 对中有 28 对的 \(|R-V|>5^\circ\)，所以这批资料不能支持把 \(5^\circ\) 当作统一设备误差上界。按相机报告方向的细分如下。

| 方向 | 配对 | 超过 \(5^\circ\) | 模糊 | 硬切点分歧 | 相机标签落在允许集合外 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 逆时针 | 38 | 16 | 2 | 0 | 0 |
| 顺时针 | 40 | 12 | 4 | 3 | 0 |
| 合计 | 78 | 28 | 6 | 3 | 0 |

这是对发布记录的校准复算。切点档缺失集中，样本独立性、缺失机制和硬件误差的跨条件迁移均未校准。把相机角度当作同一物理量的独立参照可以检验仪器错分。目标 3 还需要独立写入、隔离监测和在转角之后另行记录的输出。

另核查 Mendes 等在 PUCPR 的压缩空气装置，固定提交 `8151782797211fa381ddfc97d267cef5d1790920`。其随机阶跃表有 15,466 行 4 Hz 同步记录，含阀门开度命令和前后压力读出，原始表 SHA-256 为 `addb6d1982928a43d4c10d2e17aae037583f4de3a8175e448e7d0ab21cd6440e`。档案无实际阀门位置读出，滤波压力沿用已有测量。这份候选仅核对模式和覆盖。现实线下一优先级是找到与 Tracer 类似的独立同步校准，同时有独立的后续输出和完整发出命令表。[装置接口](https://github.com/Matheus2091/pressure-plant-case-study/blob/8151782797211fa381ddfc97d267cef5d1790920/README.md#L30-L65) · [固定随机阶跃表](https://github.com/Matheus2091/pressure-plant-case-study/blob/8151782797211fa381ddfc97d267cef5d1790920/data/Random%20Steps_4.csv)

## 复算

将下面的 Python 保存为 `verify_tracer.py`。在临时目录下载四表并执行，脚本核对全部摘要。它独立复现配对规则，并进行上表的切点校验。

~~~bash
base='https://raw.githubusercontent.com/Narcis-Abella/tracer-odom-calibration/9b25bf82fa11049af163455163b736a1b333a6ec'
curl -fLsS "$base/data/merged_20260317.csv" -o tracer.csv
curl -fLsS "$base/data/resultados_20260317.csv" -o ros.csv
curl -fLsS "$base/data/aruco_iters.csv" -o camera.csv
curl -fLsS "$base/data/aruco_iters_sync.csv" -o camera-sync.csv
python3 -E verify_tracer.py tracer.csv
~~~

~~~python
import csv
from collections import Counter, defaultdict
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import sys

file = Path(sys.argv[1])
assert sha256(file.read_bytes()).hexdigest() == "0614c8a10b30df1847e2e0793c894ef708e6e2119b999f3206f590d367ab1e13"
threshold, tolerance = D(90), D(5)
totals = Counter()
directions = defaultdict(Counter)
commanded = Counter()
with file.open(newline="") as source:
    reader = csv.DictReader(source)
    assert reader.fieldnames == ["n", "vel_max", "acel", "angulo_objetivo", "direccion", "angulo_odom", "angulo_real"]
    for row in reader:
        estimate, camera = (abs(D(row[key])) for key in ("angulo_odom", "angulo_real"))
        assert estimate.is_finite() and camera.is_finite()
        failed = abs(estimate - camera) > tolerance
        ambiguous = threshold - tolerance <= estimate < threshold + tolerance
        mismatch = (estimate >= threshold) != (camera >= threshold)
        outside = mismatch and not ambiguous
        assert not outside or failed
        calibration_counts = dict(
            pair=1, exceeds_tolerance=failed, ambiguous=ambiguous, mismatch=mismatch, outside=outside,
        )
        totals.update(calibration_counts)
        directions[row["direccion"]].update(calibration_counts)
        commanded[row["angulo_objetivo"]] += 1
assert totals["pair"] == 78
print("Commanded angles:", sorted(commanded.items()))
print("All pairs:", dict(totals))
for direction, counts in sorted(directions.items()):
    print(direction, dict(counts))

def read_fixed(name, digest):
    path = file.with_name(name)
    assert sha256(path.read_bytes()).hexdigest() == digest
    with path.open(newline="") as source:
        return list(csv.DictReader(source))

ros = read_fixed("ros.csv", "d51b20bdf405f3c8893bd611abe5cebaff3a8ff114d59e38802a455b0a69f127")
camera = read_fixed("camera.csv", "760f9b99c8b07f69ff1d250ef0606be4111dd956edf22a53ae87ecf3689fe0c0")
sync = read_fixed("camera-sync.csv", "1f00fad830cc8cf7e7931fa6eb3d5368f1643f134ac3bc1b803eaad1f3973a6d")
assert Counter(row["tipo"] for row in ros) == {"RUN": 108, "SYNC_START": 1, "SYNC_END": 1}
assert len(camera) == 78 and len(sync) == 32
runs = [row for row in ros if row["tipo"] == "RUN"]
start = next(row for row in ros if row["tipo"] == "SYNC_START")
end = next(row for row in ros if row["tipo"] == "SYNC_END")
start_offset = D(start["t_inicio"]) - D(sync[0]["t_inicio_video"])
end_offset = D(end["t_inicio"]) - D(sync[-1]["t_inicio_video"])
drift = end_offset - start_offset
offset = (start_offset + end_offset) / 2 if D("0.5") <= abs(drift) < 2 else start_offset
windows = [(D(row["t_inicio_video"]) + offset, D(row["t_fin_video"]) + offset)
           for row in camera]
matches, used, unmatched = [], Counter(), Counter()
for row in runs:
    marker = D(row["t_inicio"])
    eligible = [i for i, (lo, hi) in enumerate(windows) if lo - 2 <= marker <= hi + 3]
    if not eligible:
        unmatched[row["angulo_objetivo"]] += 1
        continue
    chosen = min(eligible, key=lambda i: abs(marker - windows[i][1]))
    used[chosen] += 1
    found = camera[chosen]
    matches.append((
        row["vel_max"], row["acel"], row["angulo_objetivo"], found["signo"],
        round(D(row["angulo_odom"]), 3), round(abs(D(found["delta_theta_real"])), 3),
    ))

with file.open(newline="") as source:
    released = [
        (r["vel_max"], r["acel"], r["angulo_objetivo"], r["direccion"],
         D(r["angulo_odom"]), D(r["angulo_real"]))
        for r in csv.DictReader(source)
    ]
print("Start-to-end offset change (s):", drift)
print("Replayed pairs:", len(matches), "Unique camera intervals:", len(used))
print("Unmatched command angles:", dict(unmatched))
print("Exact merged row replay:", released == matches)

assert totals == {"pair": 78, "exceeds_tolerance": 28, "ambiguous": 6, "mismatch": 3, "outside": 0}
assert drift == D("-0.0835731")
assert released == matches and len(used) == 78 and max(used.values()) == 1
assert unmatched == {"90": 30}
~~~

切点与分析口径在读取数值前已锁定，文本 SHA-256 为 `99b60e512d71a51507c13fc170b57fda4a2f544c8f8b74de605cad8434d0b04f`。

~~~text
Pinned Abella/IQS Tracer AGV, commit 9b25bf82fa11049af163455163b736a1b333a6ec, data/merged_20260317.csv. Check all matched rows, retain denominator and report raw source coverage. Use absolute turn angle, R=abs(angulo_odom), V=abs(angulo_real) in degrees based on the author's odometry and independent camera pairing. Fix t=90 degrees as a quarter turn and delta=5 degrees as an illustrative calibration tolerance, for this archive only. Compute per direction and across all pairs: count, |R-V|>5, R in [85,95), binary label disagreement, actual label outside admissible set. Also report any textual <clockwise/counterclockwise> status or missing coverage per source. Do not call the two sensor measures distinct causal mediator/outcome. Do not extrapolate the selected pairs or report transfer uncertainty without a sample design. No causal cross-layer test in this benchmark.
~~~
