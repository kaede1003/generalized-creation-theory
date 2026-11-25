# WP-N1 IBL 闭环试次时序

固定夹具的 672 个试次均来自 `PL037/2023-02-24/001` 一次主动视觉转轮任务会话。665 个试次在规定时窗内同时记录到屏幕同步标块边沿、转轮阈值和反馈分支。其余七个试次全部保留在分母。夹具的独立会话数为 1，验收范围是事件覆盖与时序。[研究计划](../docs/superpowers/plans/2026-11-26-controlled-traces-and-noisy-inputs.md#wp-n1-核对闭环事件与实际输入) · [初筛](2026-11-26-CONTROLLED-TRACE-DATA-RECON.md#ibl-实际闭环的时序记录)

## 逐试次记录

CSV 包含原始试次号、区块号、区块内试次号、任务设定的左侧概率、请求位置与对比度。请求位置为 −35° 或 +35°，分别有 371 和 301 条。请求对比度为 0、0.0625、0.125、0.25、1，依次有 142、144、128、121、137 条。12 个区块按任务设定的左侧概率 0.2、0.5、0.8 汇总，分别有 246、90、336 条试次。这些字段来自控制器日志。[原始归档](https://raw.githubusercontent.com/int-brain-lab/iblrig/c1c898afef25f176aa4fa657eeb4865e35ab69e8/iblrig/test/fixtures/online_plots_biased_iblrigv7.zip)

所有以 `_bpod_s` 结尾的字段是相对 Bpod 启动的秒数。原始事件或状态的试次局部时间加上 `Trial start timestamp`，再减去 `Bpod start timestamp`。各试次时窗条件先用局部时间判定，导出时将换算结果保留六位小数。空字段表示该时窗内没有所需记录。缺失标记及联合覆盖标记以 0 和 1 表示。[IBL 时钟换算](https://github.com/int-brain-lab/ibllib/blob/654870edd314d37e5ec9939b23d1cc9434f65752/ibllib/io/raw_data_loaders.py#L28-L66)

| CSV 读出 | 原始证据与判定 |
| --- | --- |
| `stim_on_entry_bpod_s`、`stim_on_exit_bpod_s` | 控制器 `stim_on` 状态的开始、结束。|
| `display_sync_bpod_s`、`display_sync_channel` | `stim_on` 开始后且 `closed_loop` 开始前，首个实录 `BNC1High` 或 `BNC1Low`。它检测屏幕同步标块变化。`first_bnc1_after_stim_on_*` 另保留不受闭环开始约束的第一个边沿。|
| `wheel_threshold_bpod_s`、`wheel_threshold_deg`、`wheel_threshold_channel` | 从原始 `threshold_events_dict` 取 −35° 与 +35° 编码器通道，选闭环区间内的首个实录边沿，含区间两端。`wheel_threshold_events_in_trial` 记全试次两个通道的事件总数。|
| `feedback_branch`、`feedback_entry_bpod_s`、`feedback_exit_bpod_s` | 取闭环退出当时或之后，第一个入态时间有限的 `reward`、`error` 或 `no_go` 控制器状态，并记录入态与离态。|
| `grating_readout_missing`、`feedback_delivery_readout_missing` | 全部试次均标为 1。资料含同步标块边沿和控制器分支，缺独立测得的实际光栅位置、对比度、逐帧轨迹及反馈送达信号。|

原始字段 `water_delivered` 在所有 672 行均等于进入 `reward` 时的设定量 `reward_amount` 之累计值。固定提交的任务实现也将 `reward` 定义为阀门输出命令。核对奖赏实物送达仍需另加独立读出。[IBL 任务状态机](https://github.com/int-brain-lab/iblrig/blob/c1c898afef25f176aa4fa657eeb4865e35ab69e8/iblrig/base_choice_world.py#L472-L519)

冻结初筛代码从原始行直接独立计数。新脚本从原始记录导出 CSV，再依据逐试次字段汇总。两种读法均给出同一会话的 672 条记录，覆盖如下。另按 IBL 提取器的 `stim_on` 状态结束边界复查光电边沿，671 个已识别边沿都恰好落在该状态结束时刻，另一个试次在状态区间内同样无边沿。[冻结初筛代码](2026-11-26-CONTROLLED-TRACE-DATA-RECON.md#复算入口) · [IBL 屏幕同步解析](https://github.com/int-brain-lab/ibllib/blob/654870edd314d37e5ec9939b23d1cc9434f65752/ibllib/io/extractors/training_trials.py#L510-L546)

| 读出 | 覆盖 |
| --- | ---: |
| 闭环结束当时或之后有反馈分支 | 672 / 672 |
| 闭环区间内有实录 ±35° 阈值 | 666 / 672 |
| 实录 ±35° 阈值与闭环退出同刻 | 666 / 672 |
| 刺激开启状态到闭环开始之间有同步边沿 | 671 / 672 |
| 屏幕同步、转轮阈值、控制器反馈三项齐备 | 665 / 672 |

`reward`、`error`、`no_go` 分支依次记录 563、103、6 次。671 个同步边沿距 `stim_on` 开始的中位间隔为 61.0 ms，范围为 34.4–85.5 ms。反馈入态距闭环退出为 0–0.1 ms。两项间隔分别描述同步标块和控制器的日志时序。

## 七个未齐备试次

下表给出可回查的原始事件或换算时间。时间单位为 Bpod 启动后的秒。试次 1 的同步标块首边沿在闭环开始后 95.4 ms，保留原始边沿并标记规定时窗内缺失。其余六个试次的原始两个 ±35° 通道均无事件，闭环持续 60.000000 s，`Tup`、闭环退出与 `no_go` 入态三者分别在同一试次同刻。更小的 ±2° 阈值通道在这六个试次均有记录。

| 试次 | 区块 / 左侧概率 | 请求位置 / 对比度 | 屏幕同步证据 | 转轮与反馈证据 |
| ---: | --- | --- | --- | --- |
| 1 | 1 / 0.5 | −35° / 0.125 | `stim_on` 退出与 `Tup` 同为 900.879200。闭环于 900.880400 开始，随后首条 `BNC1Low` 为 900.975800。| +35° 阈值与退出同为 901.407900，`reward` 入态于 901.408000。|
| 645 | 11 / 0.8 | +35° / 0 | `BNC1High` 3695.311100 | 无 ±35° 事件，`Tup` 与 `no_go` 于 3755.312200。|
| 653 | 11 / 0.8 | −35° / 0.0625 | `BNC1High` 3797.142200 | 无 ±35° 事件，`Tup` 与 `no_go` 于 3857.143200。|
| 661 | 11 / 0.8 | −35° / 0 | `BNC1Low` 3962.246299 | 无 ±35° 事件，`Tup` 与 `no_go` 于 4022.247499。|
| 662 | 11 / 0.8 | −35° / 0.25 | `BNC1Low` 4026.428299 | 无 ±35° 事件，`Tup` 与 `no_go` 于 4086.429299。|
| 667 | 12 / 0.2 | −35° / 0 | `BNC1Low` 4154.359099 | 无 ±35° 事件，`Tup` 与 `no_go` 于 4214.360199。|
| 670 | 12 / 0.2 | +35° / 0.0625 | `BNC1Low` 4270.590199 | 无 ±35° 事件，`Tup` 与 `no_go` 于 4330.591399。|

## 匹配回放与重启条件

1. 在观察反馈前固定可见背景及请求条件，登记区块、概率、位置、对比度和设备配置。以独立动物或会话作为设计和推断单位。同一动物的重复会话按动物聚类，试次及区块保留为单位内记录。在同背景中随机分配实时耦合或匹配回放，回放轨迹取自独立批次并在分配前锁定来源和摘要。记录全部分配，包括启动、同步或送达失败。
2. 用与控制事件同一时钟的独立光学读出核对实际光栅的出现、位置、对比度和逐帧轨迹，并独立检测分支所指定的反馈送达。先用独立批次锁定时钟误差、刺激匹配容差、帧丢失与反馈读出判据。两臂保持相关设备、时延及提示条件相同。按区块和刺激条件核对分配、时钟、实际输入匹配及反馈送达后才作比较。
3. 暂定联合终点为“独立确认预定实际刺激已送达，且其后本试次第一个反馈分支是 `reward`”。正式采集前固定兑现反馈的检测窗、闭环时间上限、全部分配单位的分母及缺失处理。反馈通道须独立核对 `reward` 对应的实物送达。按臂报告联合事件及两项边缘，保留未确认送达与无法判定的记录，并报告缺失全计为事件和全计为非事件的界限。匹配达到事前标准后，可检验两臂联合率是否有差异。

目前可复验的夹具只有单一闭环会话。推进比较需取得足够的独立会话、可追踪的随机分配与匹配回放、同一时钟的实际刺激和反馈送达记录。四项核对完成前，现有结果止于事件时序，保留匹配回放的经验效应待测。[反馈验证规程](../docs/FEEDBACK_VALIDATION_PROTOCOL.md)

## 风洞原始资料的停止点

对两个作者公布的 ZIP 重新发起 HTTP Range GET，当前运行环境的 HTTPS 代理对 CONNECT 均返回 403。可核对的作者配置与生成器描述 50 次随机设值，分别把下风压力**读数**设为 93,000 或 95,000 Pa，并读取下一条风扇负载测量。作者配置与生成器支持上述协议。论文链接登记为书目，原始测量本轮未取得。取得 ZIP 并核对官方 MD5 后，应先复核 50 次设值记录、随机分配、命令、压力读数、负载及计数时钟。估计实际物理压力的作用还需独立压力读出。[论文](https://doi.org/10.1038/s42256-024-00964-x) · [随机设值配置](https://github.com/juangamella/causal-chamber/blob/c2b307036446b8d3ca173e9f41ff465b7111819a/datasets/wt_pc_validate_v1/wt_pc_validation_configs.csv) · [生成器](https://github.com/juangamella/causal-chamber/blob/c2b307036446b8d3ca173e9f41ff465b7111819a/datasets/wt_pc_validate_v1/generators/binary_interventions.py)

| 作者原始归档 | 官方 MD5 |
| --- | --- |
| [随机设值 `wt_pc_validate_v1`](https://github.com/juangamella/causal-chamber/blob/c2b307036446b8d3ca173e9f41ff465b7111819a/datasets/wt_pc_validate_v1/README.md#L19-L21) | `3763de7a1a2715d5789d6e95464249c0` |
| [PID 运行 `wt_pressure_control_v1`](https://github.com/juangamella/causal-chamber/blob/c2b307036446b8d3ca173e9f41ff465b7111819a/datasets/wt_pressure_control_v1/README.md#L19-L21) | `8cb1c9bf19cedc5baea7a9c15e54af6a` |

## 复算

在仓库根目录用 Python 标准库生成 CSV。添加 `--summary` 会把覆盖数、分支计数及七个不齐备的试次号写到标准错误，CSV 留在标准输出。程序先核对 ZIP 与成员 `online_plots.jsonable` 的 SHA-256。将任意字节附加到 ZIP 后，程序以退出码 2 拒绝输入，标准输出为空。

~~~bash
curl -fsSL https://raw.githubusercontent.com/int-brain-lab/iblrig/c1c898afef25f176aa4fa657eeb4865e35ab69e8/iblrig/test/fixtures/online_plots_biased_iblrigv7.zip -o ibl-closed-loop.zip
python3 -E scripts/replay_ibl_timeline.py ibl-closed-loop.zip --summary > ibl-timeline.csv
wc -l ibl-timeline.csv
sha256sum ibl-timeline.csv
~~~

| 文件 | SHA-256 |
| --- | --- |
| ZIP | `be58016dbef2344a864b82c715473dabcbe558b43455930c57d04d06aee53983` |
| ZIP 成员 | `af3ce77aa72961b99ecb6c8c9f8cba8be846d8d84b33d82764275e84adc67b7d` |
| CSV（672 条试次与一行表头） | `098096ed2d5ebcdb1042fd9b190db61076ff1552d6061a0cf9e9e92b97bdf04f` |
