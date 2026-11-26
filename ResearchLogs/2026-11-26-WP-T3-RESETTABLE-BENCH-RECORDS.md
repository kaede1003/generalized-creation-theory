# 目标 3 · 重复装置记录的对时、归组与复位准入

从 `b767907` 接续。公开装置可以先验证原始传感器记录及试次时间，再检查它能否提供同一潜在类型的多路线比较。本包新筛查两类旋转机械数据和一个实体机器人复位程序。数值复算锁定时间轴及表头，未比较振动或转速读出效果。[交叉顺序的残留界](2026-11-26-WP-T3-CROSSOVER-CARRYOVER.md)

## SQ 轴承台架的原始配对

Liu 等的物理轴承台架用压电加速度计，并独立采集速度脉冲。发布目录有 52 条双通道记录。说明记载每次从静止经人工调节加速至 3,000 rpm，再回静止，所述采集长度约 15 秒。固定 Git 提交 `86e5e5c09dd01547f7d549b689cac1ab4dad4fd9`，在看信号值前选定正常类 `NC/REC3642` 的两份原始数据。源头栏注明 25,600 Hz 和 460,800 个样本。独立复算确认两个通道的 460,800 个时间坐标逐条一致且严格递增，首末为 0 与 17.9999609 秒。记录的导出长度约 18 秒；未据协议文字裁剪到 15 秒或划定加速、恒速和减速边界。[论文 DOI](https://doi.org/10.1016/j.ymssp.2022.110071) · [固定协议](https://github.com/shenliuuu/SQ-dataset-with-variable-speed-for-fault-diagnosis/blob/86e5e5c09dd01547f7d549b689cac1ab4dad4fd9/README.md#L19-L54) · [通道说明](https://github.com/shenliuuu/SQ-dataset-with-variable-speed-for-fault-diagnosis/blob/86e5e5c09dd01547f7d549b689cac1ab4dad4fd9/ReadMe/ReadMe.txt#L10-L14)

正常类 `REC3642–REC3650` 的九份采集头从档案时刻 2015-10-30 22:40:48 到 22:44:57，相邻差为 24、28、47、34、33、51、16、16 秒。两段 16 秒比锁定原始导出窗短。采集头没有说明该时刻代表触发、写入文件还是其他事件，用它不能保证窗口不重叠或已充分复位。记录有故障类别标签，未见装置序列号、随机路线、完整前后状态基线、独立复位公差或残留校准。可接续的是同次记录的时间轴测试；实际路线及复位有效性尚不能验收。[正常类原始目录](https://github.com/shenliuuu/SQ-dataset-with-variable-speed-for-fault-diagnosis/tree/86e5e5c09dd01547f7d549b689cac1ab4dad4fd9/NC)

## 另外两个现场证据边界

SEU 驱动链台架以文件名区分转速与负载，且文档列出扭矩和分处多点的振动通道。固定在 `9732a2820f4cdf91fa7d1d0cc95442376660f5dd`。两份健康档案 `Health_20_0.csv`、`Health_30_2.csv` 内部标题却都为 `Health_20_0_1-10`。各有 1,048,576 个物理文本行，头部宣称数据行 4,194,304，发布说明未核验两种计量的关系。命名差异无法独立确认真实速度、负载和路线处理，每个通道的时间起点也未由头部给定。两完整文件摘要依次为 `ca04b9a073e16a2571cd4fe84f0deca6831214726111effc8a34cb25a79ed4bf`、`1fe71abc261df79e473f92b1059aafd28e018a8e39b04adebdc2a7d9873e184d`。资料止于字段与归组核对。[原始说明](https://github.com/cathysiyu/Mechanical-datasets/blob/9732a2820f4cdf91fa7d1d0cc95442376660f5dd/README.md#L13-L16) · [固定文件](https://github.com/cathysiyu/Mechanical-datasets/tree/9732a2820f4cdf91fa7d1d0cc95442376660f5dd/gearbox/gearset)

TriFingerPro 原始自检程序提供一个实际复位规则。九个关节以指定初值驱动 1,000 个控制步，再独立读取关节位置。目标位置和读数的欧氏偏差超过 0.2 判失败。只有达标后才记录无接触指尖力基线。该程序可作为复位日志设计参照，观察范围是关节位置和指尖力，其他隐藏机械状态及残留并未用该自检测量。这里核验的是原始程序，未运行外部硬件。[固定代码第 295–345 行](https://github.com/open-dynamic-robot-initiative/robot_fingers/blob/957ce3850a5e30b6ead8e241650153af5fd2bf17/scripts/trifingerpro_post_submission.py#L295-L345)

要把重复装置资料纳入同类型联结，最低需要设备／试次标识、完整分配次序、独立复位的范围及失败记录、可比的实际中介历史、单独记录的后续输出。仍缺这些字段时，可接续的设计是在同一第二期增加独立观测的新鲜基线或校准过的空操作。

## 复算

将代码块保存为 `verify_sq_clocks.py`。命令下载一对锁定原始记录。程序随后只读其他采集头和 SEU 标题，不做信号值比较。每个完全下载的文件按固定 SHA-256 核对。

~~~bash
base='https://raw.githubusercontent.com/shenliuuu/SQ-dataset-with-variable-speed-for-fault-diagnosis/86e5e5c09dd01547f7d549b689cac1ab4dad4fd9/NC'
curl -fLsS "$base/REC3642_ch2.txt" -o REC3642_ch2.txt
curl -fLsS "$base/REC3642_ch3.txt" -o REC3642_ch3.txt
python3 -E verify_sq_clocks.py .
~~~

~~~python
from datetime import datetime
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import sys
from urllib.request import Request, urlopen


def metadata(lines):
    out = {}
    for line in lines:
        head, _, tail = line.strip().partition("\t")
        out[head.rstrip(":")] = tail
    return out


prefix = ("https://raw.githubusercontent.com/shenliuuu/SQ-dataset-with-variable-speed-for-fault-diagnosis/"
          "86e5e5c09dd01547f7d549b689cac1ab4dad4fd9/NC/")
root = Path(sys.argv[1])
files = [root / f"REC3642_ch{channel}.txt" for channel in (2, 3)]
digests = [
    "cf20c976de983dd89ae1baa943bfbe086b80ba2cd631f0961ee588dd88c1e2c5",
    "d3ae89597204cb175897f41fea73537af534493043383cc9f4ca9675a31ff8fa",
]
for path, digest in zip(files, digests):
    assert sha256(path.read_bytes()).hexdigest() == digest

with files[0].open(encoding="ascii") as vibration, files[1].open(encoding="ascii") as speed:
    headers = [metadata([next(source) for _ in range(16)]) for source in (vibration, speed)]
    for h, channel in zip(headers, (2, 3)):
        assert h["Signal Name"] == f"ch{channel}"
        assert h["Data Acquisition Time"] == "2015/10/30 22:40:48"
        assert h["Block Size"] == "460800" and h["Sample Rate"] == "25600"
        assert D(h["X Axis Step"]) == D(1) / D(25600)
    previous = None
    for i, (left, right) in enumerate(zip(vibration, speed, strict=True)):
        axis0, axis1 = left.split("\t", 1)[0], right.split("\t", 1)[0]
        assert axis0 == axis1
        time = D(axis0)
        assert previous is None or time > previous
        assert abs(time - D(i) / D(25600)) <= D("5e-8")
        previous = time
    assert i + 1 == 460800 and previous == D("17.9999609")
print("Identical, increasing axis of 460,800 rows. Inclusive endpoint:", previous)

times = [datetime.strptime(headers[0]["Data Acquisition Time"], "%Y/%m/%d %H:%M:%S")]
for record in range(3643, 3651):
    req = Request(prefix + f"REC{record}_ch2.txt", headers={"Range": "bytes=0-4095"})
    with urlopen(req, timeout=15) as source:
        header = metadata(source.read(4096).decode("ascii").splitlines()[:16])
    times.append(datetime.strptime(header["Data Acquisition Time"], "%Y/%m/%d %H:%M:%S"))
gaps = [int((b - a).total_seconds()) for a, b in zip(times, times[1:])]
assert gaps == [24, 28, 47, 34, 33, 51, 16, 16]
print("Normal-condition header times:", times[0], times[-1])
print("Acquisition header gaps in seconds:", gaps)

seu = ("https://raw.githubusercontent.com/cathysiyu/Mechanical-datasets/"
       "9732a2820f4cdf91fa7d1d0cc95442376660f5dd/gearbox/gearset/")
for name in ("Health_20_0.csv", "Health_30_2.csv"):
    req = Request(seu + name, headers={"Range": "bytes=0-4095"})
    with urlopen(req, timeout=15) as source:
        rows = source.read(4096).decode("ascii", errors="replace").splitlines()
    title, = [line.split("\t")[1] for line in rows[:20] if line.startswith("Title:")]
    assert title == "Health_20_0_1-10"
    print(name, "internal Title:", title)
~~~

SQ 口径事前锁定，文本 SHA-256 为 `bd14699842904cd4007b5d8972631f0c90c19cbc1321fda9e21238fe705e7112`。

~~~text
Pin Liu et al. physical SQ bearing testbed at commit 86e5e5c09dd01547f7d549b689cac1ab4dad4fd9. Before raw value analysis, fix NC/REC3642 instrument record as a pairing/schema audit only. Read file digests, acquisition headers, declared and parsed sample count, step, span, and exact agreement of both raw time coordinates. Keep vibration and speed pulse values unopened. Do not treat a repeated bearing text label or a return-to-rest protocol as randomized route assignment, independent reset validation, or a verified matching history. Report any protocol-duration versus raw-axis mismatch.
~~~
