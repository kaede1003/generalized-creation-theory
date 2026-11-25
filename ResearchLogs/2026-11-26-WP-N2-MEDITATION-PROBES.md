# WP-N2 冥想探针的应答覆盖与观察边界

OpenNeuro `ds001787` v1.1.1 的 24 名登记参与者共有 40 个带事件表的会话。按同一会话内相邻首题标记确定窗口，943 个完整窗口中有 937 个记录了至少一条应答，6 个记录了零条。另有 40 个末次窗口。脚本逐参与者、逐会话输出计数和末次窗口时间，并检查固定发布版的事件表、字段字典、参与者元数据和 EEG 时长元数据。[数据发布版](https://doi.org/10.18112/openneuro.ds001787.v1.1.1) · [复算脚本](../scripts/replay_meditation_probe_windows.py) · [研究计划](../docs/superpowers/plans/2026-11-26-controlled-traces-and-noisy-inputs.md#wp-n2-自报告的测量边界)

## 事件覆盖和观察时间

沿用研究计划登记的终点。若一条 `trial_type=response` 的记录严格晚于本次 `stimulus` 首题时点，且严格早于同一会话的下一首题时点，将该窗口记为有应答。完整窗口只要求两端首题事件均有记录。事件表共有 3,133 条记录，其中首题 983 条、应答 2,143 条，另有 `STATUS` 五条和 `n/a` 两条。首题之前无应答行，所有 `response_time` 均为 `n/a`。全部事件的 `onset` 与零基 `sample / 256` 完全一致，同一文件内时点严格递增。完整窗口间隔中位数为 95.328125 秒。[发布字段字典](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/task-meditation_events.json) · [会话元数据示例](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/sub-001/ses-01/eeg/sub-001_ses-01_task-meditation_eeg.json)

| 会话编号 | 覆盖参与者 | 完整窗口 | 至少一条应答 | 0 条 | 1 条 | 2 条 | 3 条 | 末次窗口 | 末次窗口应答数分布（0／1／2／3 条） |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `ses-01` | 24 | 604 | 600 | 4 | 106 | 284 | 210 | 24 | 1／7／9／7 |
| `ses-02` | 15 | 329 | 328 | 1 | 56 | 135 | 137 | 15 | 1／2／5／7 |
| `ses-03` | 1 | 10 | 9 | 1 | 0 | 6 | 3 | 1 | 0／0／1／0 |
| 合计 | 24（去重） | 943 | 937 | 6 | 162 | 425 | 350 | 40 | 2／9／15／14 |

末次首题至同表最后事件的时长为 0 至 23.3125 秒，中位数 7.2734375 秒。40 份 EEG 侧表均登记了连续记录和 `RecordingDuration`，且各事件都在对应的记录时段内。以侧表时长为记录末端，末次首题至该末端为 7.3125 至 225.5390625 秒，中位数 55.546875 秒。两处末次应答计数为零的窗口中，首题本身就是最后事件，距 EEG 末端仍分别有 20.91796875 秒（`sub-010/ses-02`）和 7.3125 秒（`sub-018/ses-01`）。EEG 侧表只给出采集时长，末次窗口缺少下一首题标记和可核验的应答期结束标记。40 个末次窗口均单列为可能右截尾，排除在 943 个完整窗口之外。

24 人中 9 人有一个会话，14 人有两个会话，1 人有三个会话。会话内窗口共享同一参与者及记录条件，重复会话也依赖同一参与者。任何后续预测比较按参与者留出，其所有会话和窗口同进同出。这里只有可观察的应答覆盖，零应答完整窗口留在分母中，无法由事件表判定漏答的是哪一道题。经验组由既有经验区分，训练因果作用与独立心理状态需另有输入记录和校准。[参与者分组说明](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/participants.json)

## 三道题的来源、编码和重启条件

发布字典明确标记 `128` 为首题开始。`2`、`4`、`8` 分别为三个应答选项的事件码，均可出现在任一道题，分别有 1,131、754、258 条记录。`16` 表示意外应答，发布表的两条该码记录均标作 `n/a`。没有经字典标注的第二题、第三题开始事件。固定版本 README 只说明参与者报告专注和走神程度。一个公开的独立复算把原行为文本的题序解释为冥想深度、走神深度、困倦，并按日志中的 `Key` 和 `status` 解析题号和按键。它也报告 `sub-013` 与 `sub-014` 的行为日志身份无法核定。此处将这些说明作为待核线索，仍按发布的参与者编号保留全部会话；两者的事件表有各自不同的记录。题目逐字文本、实际播放时序及每条 EEG 应答行的题号都尚未经原件复核。[发布 README](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/README) · [发布字段字典](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/task-meditation_events.json) · [独立复算说明](https://github.com/evavillar/ds001787-meditation-reanalysis/blob/43d4dd46c74c7b323cdb5dbcaeb975cb3d9f931b/README.md#pipeline)

固定版 GitHub 镜像及 raw 地址返回 `code/run_mw_experiment6.m` 和 `code/MW_Current_TextFileBIDS.zip` 的 annex 指针。程序预期 5,996 字节，MD5 为 `3b9a09033ab014d53f465a4f2e80f840`。行为文本 ZIP 预期 360,317 字节，MD5 为 `750c4b5c81c8059a5ec6a61bbfe8dc34`。官方 OpenNeuro、annex 公共 S3 版本对象、PubMed 与期刊全文访问均在此次运行中被网络代理拒绝，CONNECT 返回 403。可见的 GitHub 复算仓库引用发布版的行为 ZIP，仓库本身未附原始文本。工作包以事件覆盖和时序为终点。[程序指针](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/code/run_mw_experiment6.m) · [行为文本指针](https://github.com/OpenNeuroDatasets/ds001787/blob/ffbea891000d0d2b81f8780e57def420e4cb01a7/code/MW_Current_TextFileBIDS.zip) · [程序 S3 对象](https://s3.amazonaws.com/openneuro.org/ds001787/code/run_mw_experiment6.m?versionId=kWFuqrOrNEHzpYigxTjq41c5XrEyHr6h) · [行为文本 S3 对象](https://s3.amazonaws.com/openneuro.org/ds001787/code/MW_Current_TextFileBIDS.zip?versionId=bwyTleXe4m0zWObhOC.vuI1r5IJp3wYO) · [作者论文](https://pubmed.ncbi.nlm.nih.gov/27815577/)

取得并核验刺激程序、相应音频及行为日志后，先查清三题文字、程序送达顺序、按键与题号、超时及取消逻辑，再按参与者与会话把带题号的行为时点对齐至 EEG 首题和应答事件。对齐需逐一确认，明确漏答、取消、无法配对的会话及末次应答期结束。论文能核验的题目说明可用于定义候选终点；逐事件题号仍需可验证的日志对应。届时才登记特定题目的自报告终点并比较预测。潜在状态和练习的因果比较须另有独立标定及可核验的实际输入。

## 复算

脚本使用 Python 标准库，输出一份含 40 行的会话级 CSV。以重新检出的版本复算得到逐字节相同的 CSV。独立读法按发布表首题行的位置切分，并逐会话复核时间和计数。分别改写参与者表、参与者字典、事件字典、事件表、EEG 侧表，或移走任一事件表，脚本均在写出 CSV 前拒绝输入。

```bash
git clone --depth 1 --branch 1.1.1 https://github.com/OpenNeuroDatasets/ds001787.git
python3 scripts/replay_meditation_probe_windows.py ds001787 > meditation-probe-sessions.csv
```

固定提交为 `ffbea891000d0d2b81f8780e57def420e4cb01a7`。两个清单分别取事件文件和 EEG 侧表，按路径排序，每行含文件 SHA-256、两个空格与相对路径，使用 LF 换行。

| 固定输入 | SHA-256 |
| --- | --- |
| 事件表清单 | `07b496efb99108e62fe8340a40e660e14386c1b2600dee8190d2beb4d75e0465` |
| EEG 侧表清单 | `e33626635886e57ec5a35d9e327538f14712e81499abb40b8bae720380759ec8` |
| `participants.tsv` | `306d86d218197bddc0d89ed2cac78972c2114c6b77a93fa3e26bf22f64a66230` |
| `participants.json` | `7be33f386a22fe240237e0aa49290fbf19f58aaea6b54920918d77ab36102cd2` |
| `task-meditation_events.json` | `99b377aa03f522dce59addfec4643f36f90b865266111c3db5381a4d686c31d4` |
| 会话级 CSV | `48fd5bb985cfde7ade9d644db36bce158d9c357394b0855543e5be613ca10bc8` |
