# 目标 4 · 三时限的独立位置记录与行差复算

从 `bee80b5` 接续。三时限秩检验需要同一个状态定义与同一制备口径。这里在真实步行位置记录上按一个冻结的状态定义检查三时限的对齐、误分类和描述性 Hankel 子式。[有限状态秩界](2026-11-26-WP-T4-FINITE-HISTORY-RANK.md)

## 归档与口径

Li、Cao 与 Hanebeck 发布的 `ISAS-Walk1.bag` 记录室内步行时 UWB 与独立 HTC Vive 位置。作者配置把 Vive 当作参照，并记录了测量模型的偏移参数。本轮用原始 `/rtls_pose`，没有改用其融合估计。固定提交 `75bf5a32f1a8e5c3046a5bd1a1ddf659fa996f7d`，包长 3,215,961 字节、SHA-256 `ca577e3666ad5876aa8347289a98793b8da0e68b5db459f2d7d69a6adcacd944`。实际两通道索引分别为 970 个 UWB、3,168 个 Vive。未使用 IMU 或图像读出。[原论文 DOI](https://doi.org/10.1109/LRA.2023.3281932) · [作者配置](https://github.com/KIT-ISAS/SFUISE/blob/75bf5a32f1a8e5c3046a5bd1a1ddf659fa996f7d/sfuise/config/config_test_isas-walk1.yaml#L1-L19) · [原始 ROS 包](https://raw.githubusercontent.com/KIT-ISAS/SFUISE/75bf5a32f1a8e5c3046a5bd1a1ddf659fa996f7d/dataset/ISAS-Walk1.bag)

读值前固定采用同一包接收时标。在每个 UWB 起点分别找最近于 +100、+200、+300 毫秒的 UWB 终点，容差各 35 毫秒。每个被选时刻都须有 15 毫秒之内的 Vive 位置。相等距离取较早值。用第一个共同记录的两传感器各自位置固定各自原点，此后两个通道均把距固定原点至少 1.00 米标为 1。这个状态定义在三个时限不变；不拟合空间变换，不调阈值。点的距离范数对刚性旋转平移不变；两设备的实际追踪点、感测延迟和相对尺度尚未独立核验。

## 三时限复算结果

三时限共同窗口 953 个，其中起始 Vive 标签为 0 的 389 个，为 1 的 564 个；17 个起点缺至少一个足够近的 UWB 终点，没有因欠缺近距离 Vive 配对额外排除。两通道读出均为有限值。UWB 表头帧名为空，Vive 为 `vive/reference`。接收时标减消息内时标的中位数分别为 2.643 与 1.261 毫秒。这些是各通道的原始差，不是跨传感器真时延的独立校准。

| 名义时限 | Vive／UWB 终点四格 \(00,01,10,11\) | UWB 接收时标间隔范围 |
| --- | --- | --- |
| 100 毫秒 | 5，384，0，564 | 73.483–130.894 毫秒 |
| 200 毫秒 | 5，384，0，564 | 172.800–233.984 毫秒 |
| 300 毫秒 | 3，386，0，564 | 274.312–334.479 毫秒 |

在这个锁定口径下，以 Vive 为参照，UWB 在三个预测时限均几乎把所有终点标为 1。由表得到的参考 0 上的误报率为 \(384/389,384/389,386/389\)，参考 1 上的灵敏度均为 1。此一阈值和记录无法提供区分度好的二元检测校准。未外推至其他阈值、几何或装置。

按同一起始 Vive 标签分为两组，得到三个 UWB 终点行差 \((5,5,3)/389\)。直接构造 \(d_1d_3-d_2^2\) 为 \(-10/151321\)。Vive 自身的同口径子式为 \(-208176179/48134604816\)。这是完成验证流程的描述性数值。起始状态由自然运行读数决定，窗口大量重叠，匹配时差也不是完全等步长。这里无相应显著性拒绝或因果解释。要用于正式秩检验，需要独立制备已匹配的完整输入、同一实际物理命令、已校准时限和跨时限可信读出，再给全部行差的联合误差。

## 复算

保存代码为 `verify_walk_horizons.py`，使用 rosbags 0.10.11 和固定原始包。它只反序列化两路位置；锁定的其余数据不用读取。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/KIT-ISAS/SFUISE/75bf5a32f1a8e5c3046a5bd1a1ddf659fa996f7d/dataset/ISAS-Walk1.bag' -o ISAS-Walk1.bag
python3 -m pip --disable-pip-version-check install --target ./bag-deps 'rosbags==0.10.11'
PYTHONPATH=./bag-deps python3 verify_walk_horizons.py ISAS-Walk1.bag
~~~

~~~python
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import dist, isfinite
from pathlib import Path
from statistics import median
import sys

from rosbags.rosbag1 import Reader
from rosbags.typesys import Stores, get_typestore

bag = Path(sys.argv[1])
assert sha256(bag.read_bytes()).hexdigest() == "ca577e3666ad5876aa8347289a98793b8da0e68b5db459f2d7d69a6adcacd944"
tag, reference = "/rtls_pose", "/vive/transform/tracker_1_ref"
typestore = get_typestore(Stores.ROS1_NOETIC)
times = {topic: [] for topic in (tag, reference)}
points = {topic: [] for topic in (tag, reference)}
frames = {topic: Counter() for topic in (tag, reference)}
header_offsets = {topic: [] for topic in (tag, reference)}
with Reader(bag) as reader:
    selected = [connection for connection in reader.connections if connection.topic in times]
    for connection, reception, raw in reader.messages(connections=selected):
        name = connection.topic
        parsed = typestore.deserialize_ros1(raw, connection.msgtype)
        point = parsed.pose.position if name == tag else parsed.transform.translation
        vector = (point.x, point.y, point.z)
        assert all(map(isfinite, vector))
        times[name].append(reception)
        points[name].append(vector)
        frames[name][parsed.header.frame_id] += 1
        stamp = parsed.header.stamp
        header_offsets[name].append(reception - stamp.sec * 10**9 - stamp.nanosec)

assert [len(times[name]) for name in (tag, reference)] == [970, 3168]
for name in times:
    assert all(a <= b for a, b in zip(times[name], times[name][1:]))
    delta = header_offsets[name]
    print(name, dict(frames[name]), "bag-header min/median/max ms:",
          [t / 1e6 for t in (min(delta), median(delta), max(delta))])


def nearest(clock, target, tolerance):
    where = bisect_left(clock, target)
    candidates = [i for i in (where - 1, where) if 0 <= i < len(clock)]
    best = min(candidates, key=lambda i: (abs(clock[i] - target), clock[i], i))
    return best if abs(clock[best] - target) <= tolerance else None


reference_at = [nearest(times[reference], t, 15_000_000) for t in times[tag]]
assert reference_at[0] is not None
fixed_zero = {tag: points[tag][0], reference: points[reference][reference_at[0]]}
bits = {name: [int(dist(v, fixed_zero[name]) >= 1.0) for v in points[name]]
        for name in times}
horizons = (100_000_000, 200_000_000, 300_000_000)
joint = {h: Counter() for h in horizons}
rates = {name: {h: Counter() for h in horizons} for name in times}
counts = Counter()
receiver_lags = {h: [] for h in horizons}
initial = Counter()
for index, t in enumerate(times[tag]):
    endpoints = [nearest(times[tag], t + h, 35_000_000) for h in horizons]
    if any(end is None for end in endpoints):
        counts["missing close radio endpoint"] += 1
        continue
    references = [reference_at[i] for i in (index, *endpoints)]
    if any(ref is None for ref in references):
        counts["missing close optical match"] += 1
        continue
    start = bits[reference][references[0]]
    initial[start] += 1
    for h, end, ref in zip(horizons, endpoints, references[1:]):
        a, b = bits[reference][ref], bits[tag][end]
        joint[h][a, b] += 1
        receiver_lags[h].append((times[tag][end] - t) / 1e6)
        rates[reference][h][start] += a
        rates[tag][h][start] += b

assert sum(initial.values()) + sum(counts.values()) == 970
print("Initial optical labels:", dict(sorted(initial.items())), "exclusions:", dict(counts))
for h in horizons:
    print(h // 1_000_000, "ms, optical/radio cells 00,01,10,11:",
          [joint[h][a, b] for a, b in ((0, 0), (0, 1), (1, 0), (1, 1))])
    print("Receiver lag min/max ms:", min(receiver_lags[h]), max(receiver_lags[h]))
for name in rates:
    contrasts = [F(rates[name][h][1], initial[1]) - F(rates[name][h][0], initial[0])
                 for h in horizons]
    a, b, c = contrasts
    print(name, "first three contrasts:", [str(d) for d in contrasts],
          "and Hankel determinant:", a * c - b * b, float(a * c - b * b))

assert initial == {0: 389, 1: 564}
assert counts == {"missing close radio endpoint": 17}
cell_order = ((0, 0), (0, 1), (1, 0), (1, 1))
assert [[joint[h][cell] for cell in cell_order] for h in horizons] == [
    [5, 384, 0, 564], [5, 384, 0, 564], [3, 386, 0, 564],
]
~~~

读值前锁定文本 SHA-256 为 `c0ae50fa7e939880310ccfd66b95dee9d897a8355d0e4d326fb3ba5266d584f6`。

~~~text
Descriptive three-horizon dual position replay only. KIT-ISAS/SFUISE ISAS-Walk1.bag at 75bf5a32f1a8e5c3046a5bd1a1ddf659fa996f7d, SHA256 ca577e3666ad5876aa8347289a98793b8da0e68b5db459f2d7d69a6adcacd944. Use only /rtls_pose and /vive/transform/tracker_1_ref position values. Use bag reception timestamp and do not tune temporal offsets. For each UWB start select closest UWB time to each of +100/200/300ms, max 35ms, earlier on tie; require earliest UWB start and all analysis starts/endpoints to have nearest optical sample within 15ms, earlier on tie. Define one fixed state in each stream as distance at least 1.00m from its own recorded position at that earliest common timestamp. This fixes the event across horizons and avoids tuning a transform. Score common starts eligible at all 3 horizons. Report all exclusions, endpoint optical/UWB 2x2 tables, reported probabilities grouped by optical start label, and first-three-contrast Hankel residual for each stream descriptively. Check frames and bag-minus-header offsets independently. Overlapping windows, physical reference point, lag and nonrandom selected preparation prevent causal, mechanism or statistical rejection claims.
~~~
