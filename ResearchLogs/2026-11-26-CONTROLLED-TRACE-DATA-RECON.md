# 实际输入与反馈记录的公开数据初筛

本次先登记可量化的输入、后续事件、时钟、记录完成度与对照。不读取效应方向来挑选试次，也未估计行为、修行或跨层作用。两个固定公开版本均下载了原始事件记录，并以独立读法复算。[上一轮收敛报告](../docs/GCT_OPERATIONAL_CONVERGENCE.md) · [下一轮计划](../docs/superpowers/plans/2026-11-26-controlled-traces-and-noisy-inputs.md)

## IBL 实际闭环的时序记录

International Brain Laboratory 的采集软件仓库把一段原始任务记录作为回放测试夹具。归档固定为 `c1c898afef25f176aa4fa657eeb4865e35ab69e8`，来自一个 `PL037/2023-02-24/001` 会话的主动视觉转轮任务。本次只核对三个预先规定的时序约束。各时间在同一试次的 Bpod 时钟内比较。[原始归档](https://raw.githubusercontent.com/int-brain-lab/iblrig/c1c898afef25f176aa4fa657eeb4865e35ab69e8/iblrig/test/fixtures/online_plots_biased_iblrigv7.zip) · [时钟换算](https://github.com/int-brain-lab/ibllib/blob/654870edd314d37e5ec9939b23d1cc9434f65752/ibllib/io/raw_data_loaders.py#L28-L66) · [屏幕同步解析](https://github.com/int-brain-lab/ibllib/blob/654870edd314d37e5ec9939b23d1cc9434f65752/ibllib/io/extractors/training_trials.py#L510-L546)

| 观察到的记录 | 试次 |
| --- | ---: |
| 闭环结束当时或之后有 `reward`、`error` 或 `no_go` 状态 | 672 / 672 |
| 该试次指定的正负 35 度转轮阈值事件出现在闭环时段内，含边界 | 666 / 672 |
| 从刺激开启状态到闭环开始之间有 `BNC1` 屏幕同步边沿 | 671 / 672 |
| 同时满足三项 | 665 / 672 |

666 个符合区间的阈值事件都与闭环退出同一记录时间。屏幕同步边沿记录同步标块变化，反馈分支是控制器状态。该资料可用于复验试次事件的路由和时序。核对实际画面、奖赏送达和匹配回放，还需独立读出及带相同刺激轨迹的对照。全部试次来自同一会话。

ZIP 字节 SHA-256 为 `be58016dbef2344a864b82c715473dabcbe558b43455930c57d04d06aee53983`。唯一成员 `online_plots.jsonable` 的 SHA-256 为 `af3ce77aa72961b99ecb6c8c9f8cba8be846d8d84b33d82764275e84adc67b7d`。

## 冥想中的听觉提问与应答

OpenNeuro `ds001787` v1.1.1 的 24 名参与者分为 12 名有经验者与 12 名新手。固定发布提交为 `ffbea891000d0d2b81f8780e57def420e4cb01a7`。用 Git 树查遍会话，发现 40 个事件表，其中会话 1 有 24 份、会话 2 有 15 份、会话 3 有 1 份。初筛只枚举前两次会话，完整 Git 树同时确认了第三会话。40 份事件表覆盖全部 24 名参与者。[数据 DOI](https://doi.org/10.18112/openneuro.ds001787.v1.1.1) · [发布说明](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/README) · [字段字典](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/task-meditation_events.json)

全发布版本共有 3,133 条事件，含 983 个首题探针与 2,143 条应答。相邻首题之间的 943 个完整窗口中，恰有 0、1、2、3 条应答的窗口分别为 6、162、425、350。40 个末次窗口单独登记，文件结束前记录 0、1、2、3 条应答的末次窗口分别为 2、9、15、14。末次记录的观察时长须另行确定。其余 7 条事件归档为 `STATUS` 或 `n/a`。没有首题探针前的应答。所有 `response_time` 字段均为 `n/a`，时序复核使用 `onset`。同一事件文件内相邻首题的间隔中位数为 95.328125 秒。此计数只核对记录的提问时点和应答次数。代码字典未把每次应答唯一对应至某道题，刺激程序路径的附件在 Git 镜像是 annex 指针。[程序在发布版的位置](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/code/run_mw_experiment6.m)

分组由既有经验确定。可以测量探针后的应答记录和时序。因果训练比较还需随机化或可审查的竞争解释及额外控制。将应答解释为独立心理状态还需标定，现有数据也未提供跨层中介真值。

40 个事件文件的清单按路径排序，每行含文件 SHA-256、两个空格与相对路径。清单 SHA-256 为 `07b496efb99108e62fe8340a40e660e14386c1b2600dee8190d2beb4d75e0465`。

## 待取得的普通控制基准

Gamella、Peters 与 Bühlmann 的 Causal Chambers 风洞提供 `wt_pc_validate_v1`。固定作者代码的配置与生成器写明 50 次随机设值。设 `flag` 后把下风压力输入读数设置为 93,000 或 95,000 Pa，直接读取下一条测量，观测风扇负载。同时存在以 PID 保持读数目标的 `wt_pressure_control_v1`，记录 RPM、压力读数和控制内部量。两个作者 ZIP 的下载均返回 HTTP 403。本轮只核对协议。取得校验通过的原始记录后，先核对分配臂、实录设值、干预标记与计数时钟。研究真实装置压力需独立压力读出。[论文](https://doi.org/10.1038/s42256-024-00964-x) · [随机设值配置](https://github.com/juangamella/causal-chamber/blob/c2b307036446b8d3ca173e9f41ff465b7111819a/datasets/wt_pc_validate_v1/wt_pc_validation_configs.csv) · [作者生成器](https://github.com/juangamella/causal-chamber/blob/c2b307036446b8d3ca173e9f41ff465b7111819a/datasets/wt_pc_validate_v1/generators/binary_interventions.py) · [PID 记录](https://github.com/juangamella/causal-chamber/tree/c2b307036446b8d3ca173e9f41ff465b7111819a/datasets/wt_pressure_control_v1)

## 复算入口

把上述 IBL 原始归档保存为 `ibl-closed-loop.zip`，检出 OpenNeuro 固定版。将下方的 Python 代码保存为 `replay.py`，在同目录执行以下命令。读取的是固定版本的公开记录，输出为汇总。

~~~bash
curl -fsSL https://raw.githubusercontent.com/int-brain-lab/iblrig/c1c898afef25f176aa4fa657eeb4865e35ab69e8/iblrig/test/fixtures/online_plots_biased_iblrigv7.zip -o ibl-closed-loop.zip
git clone --depth 1 --branch 1.1.1 https://github.com/OpenNeuroDatasets/ds001787.git
test "$(git -C ds001787 rev-parse HEAD)" = ffbea891000d0d2b81f8780e57def420e4cb01a7
python3 -E replay.py ibl-closed-loop.zip ds001787
~~~

~~~python
from collections import Counter
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
from statistics import median
from zipfile import ZipFile
import csv
import json
import math
import sys

zip_path, bids = map(Path, sys.argv[1:])
assert sha256(zip_path.read_bytes()).hexdigest() == "be58016dbef2344a864b82c715473dabcbe558b43455930c57d04d06aee53983"
with ZipFile(zip_path) as archive:
    data = archive.read("online_plots.jsonable")
assert sha256(data).hexdigest() == "af3ce77aa72961b99ecb6c8c9f8cba8be846d8d84b33d82764275e84adc67b7d"
ibl = Counter()
sessions = set()
for line in data.splitlines():
    trial = json.loads(line)
    sessions.add(trial["data_file_path"])
    times = trial["behavior_data"]
    states, events = times["States timestamps"], times["Events timestamps"]
    start, end = states["closed_loop"][0]
    feedback = any(
        math.isfinite(entry) and entry >= end
        for name in ("reward", "error", "no_go") for entry, _ in states[name]
    )
    wheel = [
        t for side in ("-35", "35")
        for t in events.get(trial["threshold_events_dict"][side], [])
        if start <= t <= end
    ]
    sync = any(
        states["stim_on"][0][0] < t < start
        for key in ("BNC1High", "BNC1Low") for t in events.get(key, [])
    )
    ibl.update(["rows"])
    if feedback: ibl.update(["feedback_after_close"])
    if wheel: ibl.update(["wheel_in_closed_loop"])
    if wheel and all(t == end for t in wheel): ibl.update(["wheel_at_exit"])
    if sync: ibl.update(["display_sync_before_close"])
    if feedback and wheel and sync: ibl.update(["joint_coverage"])
print("IBL", len(sessions), dict(ibl))

with (bids / "participants.tsv").open(newline="") as stream:
    participants = {r["participant_id"]: r["group"] for r in csv.DictReader(stream, delimiter="\t")}
files = sorted(bids.glob("sub-*/ses-*/eeg/*_task-meditation_events.tsv"))
manifest = sha256()
labels, window_counts, terminal_counts, file_groups = (Counter() for _ in range(4))
gaps = []
pre_first_probe = 0
unused_response_time = 0
for path in files:
    relative = path.relative_to(bids)
    checksum = sha256(path.read_bytes()).hexdigest()
    manifest.update(f"{checksum}  {relative.as_posix()}\n".encode("ascii"))
    file_groups[participants[relative.parts[0]]] += 1
    with path.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    onsets = [Decimal(r["onset"]) for r in rows]
    assert onsets == sorted(onsets)
    response_count = None
    last_probe = None
    for row, onset in zip(rows, onsets):
        label = row["trial_type"]
        labels[label] += 1
        unused_response_time += row["response_time"] == "n/a"
        if label == "stimulus":
            if last_probe is not None:
                gaps.append(onset - last_probe)
                window_counts[response_count] += 1
            response_count, last_probe = 0, onset
        if label == "response":
            if response_count is None:
                pre_first_probe += 1
            else:
                response_count += 1
    if response_count is not None:
        terminal_counts[response_count] += 1
print("Meditation", "participants", dict(Counter(participants.values())), "files", dict(file_groups))
print("Events", dict(labels))
print("Complete windows", dict(sorted(window_counts.items())))
print("Terminal windows", dict(sorted(terminal_counts.items())))
print("Unpaired before first probe", pre_first_probe, "response_time=n/a", unused_response_time)
print("Probe gaps, median seconds", len(gaps), median(gaps))
print("Event manifest", manifest.hexdigest())
assert manifest.hexdigest() == "07b496efb99108e62fe8340a40e660e14386c1b2600dee8190d2beb4d75e0465"
~~~
