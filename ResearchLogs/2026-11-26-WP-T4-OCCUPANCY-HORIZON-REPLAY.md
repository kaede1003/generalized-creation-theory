# 目标 4 · 真实传感记录的一步和两步复算

从 `1e5294f` 接续。对齐实际输入的独立随机实验仍待找到，本包先在有真实时间戳的普通记录上核验如何从同一起始时点分别数一步和两步结果。统计量针对自然运行的房间占用标签。[二元时间组合的数学条件](2026-11-26-WP-T4-TEMPORAL-KERNEL-COMPOSITION.md)

## 归档与事前口径

原始研究用房间环境传感数据预测占用，标签来自有时标的图像判读。UCI 原入口在当前环境返回 HTTP 403。本轮使用可固定的下游合并镜像，提交 `0b23f55eda5e79610cd0d311ea0a6175782e7da1`，原始 CSV 字节 SHA-256 为 `f359200fe163933f3fbda5003d5a67eeb1fabd360751c8bb0298b1cb4a691d94`。文件的 20,560 个数据行与原始三个子集总数一致。镜像重命名且合并了表，未独立核验原始子集边界和转换细节。复算只用镜像报告的二值标签和时间戳。[原始研究 DOI](https://doi.org/10.1016/j.enbuild.2015.11.071) · [UCI 记录](https://archive.ics.uci.edu/dataset/357/occupancy+detection) · [固定合并镜像](https://github.com/aparajitad60/Room-Occupancy-Detection-Using-Sensor-Data-and-Evaluate-Machine-Learning-Models-with-Yellowbrick/blob/0b23f55eda5e79610cd0d311ea0a6175782e7da1/occupancy.csv)

按原文件顺序，任何连续三行都需两个相邻时差分别在 59–61 秒，首行即共用的起始记录。保持原顺序可直接隔开文件中的负跳时或长间隔。不给中间标签设门槛，读第一步和第二步的实际二值标签。所有 20,560 行含有效时间和二值标签。共 20,554 个三元窗有合格时距，4 个窗因两处断点排除。一个直接相邻跳时为 −674,040 秒，另一个为 619,500 秒。其他相邻时差为 59 秒 4,114 次、60 秒 12,329 次、61 秒 4,114 次。这个口径对采样名义步长作聚合，未用响应斜率校准这些时间偏差。

## 描述结果

| 起始标签 | 共用起始记录 | 下一步翻转数 | 直接两步翻转数 | 一步经验率 | 一步经验核平方预测 | 实测两步率 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 空房（0） | 15,810 | 57 | 100 | 0.36053% | 0.71543% | 0.63251% |
| 有人（1） | 4,744 | 57 | 100 | 1.20152% | 2.38427% | 2.10793% |

两个实测两步率之和为 \(51385/1875066\)，所以其单独通过二元平方根的必要且充分条件。由此不能推出它就是实测一步核的平方。两个方向的直接两步率分别比经验一步平方低约 0.083 和 0.276 个百分点。重叠窗口、原始实验条件混合、人的行为及未观测状态均可能影响这个差异。按同一起始对齐可消除分母差；观测窗仍非独立随机试次，未进行显著性拒绝，也没有制备实际输入或核对状态充分性。

这次复算检验两个实际实验步骤各自需要什么记录。真实目标 4 的下一步要同时固定完整输入、实际重复命令、同一物理步长和独立读出。之后才可用同期、同一目标总体的短长核检验已声明的范围。历史条件、选择和样本误差需分别定界。

## 复算脚本

将代码保存为 `verify_occupancy_horizons.py`。使用 Python 3 标准库，从固定镜像下载即可复算。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/aparajitad60/Room-Occupancy-Detection-Using-Sensor-Data-and-Evaluate-Machine-Learning-Models-with-Yellowbrick/0b23f55eda5e79610cd0d311ea0a6175782e7da1/occupancy.csv' -o occupancy.csv
python3 -E verify_occupancy_horizons.py occupancy.csv
~~~

~~~python
import csv
from collections import Counter
from datetime import datetime
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys


path = Path(sys.argv[1])
assert sha256(path.read_bytes()).hexdigest() == "f359200fe163933f3fbda5003d5a67eeb1fabd360751c8bb0298b1cb4a691d94"
with path.open(newline="") as source:
    reader = csv.DictReader(source)
    assert reader.fieldnames == ["datetime", "temperature", "relative humidity", "light", "C02",
                                 "humidity", "occupancy"]
    rows = [(datetime.fromisoformat(row["datetime"]), int(row["occupancy"])) for row in reader]

assert len(rows) == 20560
assert all(state in (0, 1) for _, state in rows)
seconds = [(right[0] - left[0]).total_seconds() for left, right in zip(rows, rows[1:])]
valid = [59 <= step <= 61 for step in seconds]
starts = [i for i in range(len(rows) - 2) if valid[i] and valid[i + 1]]
initial = Counter(rows[i][1] for i in starts)

def flips(offset):
    return Counter(rows[i][1] for i in starts if rows[i][1] != rows[i + offset][1])


first_count, direct_count = flips(1), flips(2)
short = [F(first_count[x], initial[x]) for x in (0, 1)]
direct = [F(direct_count[x], initial[x]) for x in (0, 1)]
squared = [q * (2 - sum(short)) for q in short]
print("Input rows:", len(rows), "Qualified triplets:", len(starts), "Excluded:", len(rows) - 2 - len(starts))
print("Rejected adjacent gaps:", sorted(Counter(s for s, ok in zip(seconds, valid) if not ok).items()))
print("Accepted adjacent gaps:", sorted(Counter(s for s, ok in zip(seconds, valid) if ok).items()))
print("Initial counts:", dict(sorted(initial.items())))
print("One/two-step flip counts:", dict(sorted(first_count.items())), dict(sorted(direct_count.items())))
for x in (0, 1):
    print("Initial", x, "short/square/direct:", short[x], squared[x], direct[x],
          "direct minus square:", float(direct[x] - squared[x]))
print("Direct flip sum:", sum(direct))
assert len(starts) == 20554
assert initial == {0: 15810, 1: 4744}
assert first_count == {0: 57, 1: 57} and direct_count == {0: 100, 1: 100}
assert sum(direct) == F(51385, 1875066)
~~~

固定分析口径在读取标签前锁定，文本 SHA-256 为 `0f6169285ce0b25c8a9b1132ae61a7e398dfd44562fd693346f892ad92e2e3fa`。

~~~text
Descriptive physical-record method calibration only. Frozen pooled UCI Occupancy Detection downstream CSV mirror commit 0b23f55eda5e79610cd0d311ea0a6175782e7da1, SHA256 f359200fe163933f3fbda5003d5a67eeb1fabd360751c8bb0298b1cb4a691d94. Use reported occupancy (binary, no relabel) and datetime only. Preserve file row order without sorting. A triplet qualifies when both adjacent time differences in file order are in [59,61] seconds. Keep full record and excluded window counts. Use exactly the same initial rows to count one-step and direct two-step flips, with row normalization by initial occupancy. Compare direct two-horizon rates with the square of the pooled short empirical kernel; report increments, boundaries, counts and exact rates. This is observational repeated-record arithmetic, no hypothesis test, preparation, completeness or causality claim. Original split identities and exact mirror transformations remain unverified.
~~~
