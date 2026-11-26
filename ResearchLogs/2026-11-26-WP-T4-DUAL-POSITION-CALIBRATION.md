# 目标 4 · 双位置通道在两个时限的实测误分类

从 `a189d51` 接续。共用读出定理要求在不同测量时限，读出与实际末态之间保持同一条件分布。这里用新的双传感器实测记录检查这两个误分类量能怎样单独复算。[共用读出判据](2026-11-26-WP-T4-SHARED-READOUT.md)

## 固定数据与配对口径

TIERS 室内位置测量的 `flight01.bag` 含同一次室内圆周运动的无线 UWB 位置和独立的光学动作捕捉位置。用四角锚点档案，固定 Git 提交 `ef44fc64f4825e1928c8b77c20cb64a106921214`。原文件 31,701,460 字节，SHA-256 为 `1cf63bd1a6f62bc612603c5388a126d16b60db3b840361bdb942f059f512eefd`。从实际索引复得 1,107 个 UWB、5,374 个光学位置和 925 个命令设点。只反序列化两个位置流，命令仅核对记录数量。[原始论文 DOI](https://doi.org/10.1109/IROS45743.2020.9341042) · [协议与字段](https://github.com/TIERS/uwb-drone-dataset/blob/ef44fc64f4825e1928c8b77c20cb64a106921214/dataset/UAV/anchors_in_room_corners/Readme.md) · [固定 ROS 包](https://raw.githubusercontent.com/TIERS/uwb-drone-dataset/ef44fc64f4825e1928c8b77c20cb64a106921214/dataset/UAV/anchors_in_room_corners/flight01.bag)

读值前固定以下口径。以 UWB 接收时标为起点，分别选择最近于加 0.30 秒和加 0.60 秒的 UWB 记录，容许各偏离 40 毫秒。开始和两个结束时刻均用 20 毫秒容差找最近光学记录，平局选较早。两通道都各自用起点到结束的三维欧氏位移判断是否达到 0.20 米。位移范数可避免对旋转平移作拟合；两个传感器可能跟踪不同参考点，机体姿态变化、标尺误差或真实延时仍会影响比较。UWB 消息无同次采集时标，配对只能使用共同的包接收时标。

## 结果和可归因范围

所有 1,107 个 UWB 和 5,374 个光学位置均有限，光学帧名全为 `world`。按锁定口径保留 1,064 个共同起点。11 个起点缺至少一个足够近的 UWB 终点，另 32 个缺足够近的光学配对。光学包接收时间相对消息内时标差的中位数约 2.317 毫秒，最大约 304.320 毫秒。这是两时标的原始差，并未校准跨传感器真实物理时差。

| 名义时限 | 光学参考与 UWB 四格 \(00,01,10,11\) | 误报率 | 灵敏度 | UWB 终点接收时差范围 |
| --- | --- | --- | --- | --- |
| 0.30 秒 | 974，56，10，24 | \(28/515\)（约 5.44%） | \(12/17\)（约 70.59%） | 263.745–336.680 毫秒 |
| 0.60 秒 | 797，115，23，129 | \(115/912\)（约 12.61%） | \(129/152\)（约 84.87%） | 563.019–638.615 毫秒 |

两时限共享开始时点但真实位移的分布及距切点远近可能各异。两个条件率估计还可受接收时差、参考点和同一轨迹内窗口重叠影响。这里描述按光学参照得到的误分类；未把差解释成检测通道漂移或使用它拒绝时间齐次。资料未制备同一实际初态的随机独立两时限组。正式应用需要各时限有独立已知最终状态，校准跨通道相对延时，记录实际输入制备及命令和读出是否扰动。

## 复算

使用 rosbags 0.10.11。把下段保存为 `verify_dual_position.py`。在一个临时目录中运行以下命令，脚本只读取已声明的两类位置值。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/TIERS/uwb-drone-dataset/ef44fc64f4825e1928c8b77c20cb64a106921214/dataset/UAV/anchors_in_room_corners/flight01.bag' -o flight01.bag
python3 -m pip --disable-pip-version-check install --target ./bag-deps 'rosbags==0.10.11'
PYTHONPATH=./bag-deps python3 verify_dual_position.py flight01.bag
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
assert sha256(bag.read_bytes()).hexdigest() == "1cf63bd1a6f62bc612603c5388a126d16b60db3b840361bdb942f059f512eefd"
topics = ("/dwm1001/tag/drone/position", "/vrpn_client_node/drone/pose")
command = "/mavros/setpoint_position/local"
positions = {name: [] for name in topics}
frame_ids, messages_seen = Counter(), Counter()
header_offsets = []
typestore = get_typestore(Stores.ROS1_NOETIC)
with Reader(bag) as reader:
    counts = {topic: sum(c.msgcount for c in reader.connections if c.topic == topic)
              for topic in (*topics, command)}
    print("Bag index counts:", counts)
    assert [counts[t] for t in (*topics, command)] == [1107, 5374, 925]
    chosen = [connection for connection in reader.connections if connection.topic in topics]
    for connection, receiver_time, data in reader.messages(connections=chosen):
        name = connection.topic
        messages_seen[name] += 1
        message = typestore.deserialize_ros1(data, connection.msgtype)
        if name == topics[1]:
            frame_ids[message.header.frame_id] += 1
            stamp = message.header.stamp
            header_offsets.append(receiver_time - 10**9 * stamp.sec - stamp.nanosec)
            point = message.pose.position
        else:
            point = message.position
        vector = (point.x, point.y, point.z)
        if all(map(isfinite, vector)):
            positions[name].append((receiver_time, vector))

tag, optical = (positions[name] for name in topics)
tag_times = [time for time, _ in tag]
optical_times = [time for time, _ in optical]
for times in (tag_times, optical_times):
    assert all(b >= a for a, b in zip(times, times[1:]))
print("Finite rows:", len(tag), len(optical), "Optical frame IDs:", dict(frame_ids))
print("Receiver minus optical header, ms (min, median, max):",
      [value / 1e6 for value in (min(header_offsets), median(header_offsets), max(header_offsets))])
assert messages_seen == {topics[0]: 1107, topics[1]: 5374}


def nearest(times, target, limit):
    index = bisect_left(times, target)
    neighbors = [i for i in (index - 1, index) if 0 <= i < len(times)]
    if not neighbors:
        return None
    chosen = min(neighbors, key=lambda i: (abs(times[i] - target), times[i], i))
    return chosen if abs(times[chosen] - target) <= limit else None


matched_optical = [nearest(optical_times, time, 20_000_000) for time in tag_times]
horizons = (300_000_000, 600_000_000)
rejected = Counter()
cells = {h: Counter() for h in horizons}
elapsed = {h: [] for h in horizons}
accepted = 0
for start, time in enumerate(tag_times):
    endpoints = [nearest(tag_times, time + h, 40_000_000) for h in horizons]
    if any(end is None for end in endpoints):
        rejected["missing tag endpoint"] += 1
        continue
    references = [matched_optical[i] for i in (start, *endpoints)]
    if any(index is None for index in references):
        rejected["missing close optical match"] += 1
        continue
    accepted += 1
    for h, end, ref in zip(horizons, endpoints, references[1:]):
        actual_label = int(dist(optical[references[0]][1], optical[ref][1]) >= 0.20)
        tag_label = int(dist(tag[start][1], tag[end][1]) >= 0.20)
        cells[h][actual_label, tag_label] += 1
        elapsed[h].append((tag_times[end] - time) / 1e6)

assert accepted + sum(rejected.values()) == len(tag)
print("Accepted starts", accepted, "; rejected", dict(rejected))
for h in horizons:
    tn, fp, fn, tp = (cells[h][actual, test] for actual, test in ((0, 0), (0, 1), (1, 0), (1, 1)))
    false_positive = F(fp, tn + fp) if tn + fp else None
    sensitivity = F(tp, tp + fn) if tp + fn else None
    print(h / 1e6, "ms", [tn, fp, fn, tp], "FPR", false_positive, "sensitivity", sensitivity,
          "tag receiver lag min/max ms", min(elapsed[h]), max(elapsed[h]))

assert accepted == 1064
assert rejected == {"missing close optical match": 32, "missing tag endpoint": 11}
ordered_cells = ((0, 0), (0, 1), (1, 0), (1, 1))
assert tuple(cells[300_000_000][cell] for cell in ordered_cells) == (974, 56, 10, 24)
assert tuple(cells[600_000_000][cell] for cell in ordered_cells) == (797, 115, 23, 129)
~~~

数据比较口径预锁定，文本 SHA-256 为 `8cf74d510fbef49f6de1ce059ac3a803e4a1268254539da2230950a6c8c64ef5`。

~~~text
Observed-data sensor calibration only. TIERS flight01.bag, corners configuration, commit ef44fc64f4825e1928c8b77c20cb64a106921214. Use UWB tag Pose and independently optical PoseStamped under both streams' bag reception times; UWB lacks an independent sensor timestamp. Do not read images or other topics' values. From each UWB record choose the closest UWB endpoint to +0.30 s and +0.60 s within 40 ms, using earlier time on ties. Require all three selected tag timestamps to have a closest finite optical record within 20 ms. Score binary observed displacement of at least 0.20 m relative to each sensor's own starting pose, using Euclidean distance to avoid rigid frame alignment. Potential differing sensor reference points, scale, and unsynchronized acquisition remain unresolved; this is descriptive calibration of paired observations. Keep all exclusion counts and fixed class denominators; support of each reference label must be checked at each horizon, no post-hoc threshold selection. No causal transition claim.
~~~
