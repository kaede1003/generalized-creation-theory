# 跨层反馈的验证协议

本轮交付三个可复验的数学结果。T128 给出同一总体上两段二元单调作用的精确锐界。T129 校正中介读出误差，并在预先限定结构差和旁路偏差时给出端到端的精确可行区间。T130 在单时刻读数分布匹配的两轮实验中给出联合事件的差异，及同层竞争机制。[T128](../ResearchLogs/2026-11-26-WP-F1-TWO-STAGE-FEEDBACK.md) · [T129](../ResearchLogs/2026-11-26-WP-F2-PROXY-AND-ROBUST-INTERVAL.md) · [T130](../ResearchLogs/2026-11-26-WP-F3-MATCHED-FEEDBACK.md)

## 实施

1. **固定因果配对。** 先给输入、输出、状态背景、控制边界和判定时限下定义。用设备读数等可重复核查的二值输入做无奖正对照。在同一初态和背景分别固定实际输入 0、1，测量对应输出。若研究修行如何改变决策，提前固定练习和决策任务，另记请求、选择和实际得到的输入。只有选择记录时，结论只约束决策。预先写明排除条件、停止规则、所用置信水平、最低可判效应、由谁保持分组盲态及独立的校准批次。
2. **独立校准并核对通道。** 以真值已知的 0、1 计算灵敏度和特异度。在两臂和实际背景用带真值的标定核查迁移，再将两项臂率和差值与标定范围比较。按背景分别估计实际输入设值失败率和代理误差。对明确的直接旁路，尽量使用失效连接或屏蔽端点作控制，先限定可接受偏离。若校准斜率的可行区间含零，保留原始两臂数据和可行集合。存在精确设值和当次代理时，分别执行上行、下行与端到端比较。分别用抽样区间和事前规定的确定性偏差上界，形成 WP-F2 的约束。
3. **生成匹配对照。** 从独立校准或先行批次为每种背景取得第一轮可验证的边缘概率 \(m\)，固定预录池的来源与摘要。记录未完成试次。第二轮随机使用当次 \(Y_1\) 或不依赖当次 \(Y_1\) 的同背景预录位。独立分配、遮蔽分组，并让读写、延时、设备和所有非目标提示在两臂匹配。若独立性、设值或匹配未达到事前范围，延迟归因并记录原因。在另设的控制臂独立固定第二轮实际输入，保留第一轮的历史记录，用于检查共同原因。若要区分跨层中介与同层通道，固定实际输入后另行操纵中介，记录潜在旁路和读出。
4. **记录全部配对。** 每个起始试次写入预定标识、独立单位、背景、臂别、校准版本、设备与预录来源。追加第一轮输出及时间、送达的实际第二轮输入及时间、第二轮输出及时间、失败标记和原因。原始记录保留分配失败与缺失的试次，公开版本按事前约定保留可复核的分母。按独立设备、会话或个体为单位，避免把同人连续区块当独立样本。
5. **计算和决定。** WP-F2 用两臂率和校准范围算两段结构差，与 \([0,1]\) 取交并检查空集。加入旁路上界，所得允许区间若与实测端点差的同时置信区间无交集，则在规定的覆盖水平下拒绝这组假设。两区间相交只说明兼容。WP-F3 先报告每臂和各背景的 \(Y_1,Y_2\) 边缘，用事先指定的单位估计「两轮均为 1」的自身臂与回放臂之差及区间。在独立改设臂估计 \(a_0,a_1\)，检查给定同一实际设值后第二轮是否仍依赖 \(Y_1\)。在通道稳定的模型下，比较预测 \(m(1-m)(a_1-a_0)\)。若有缺失，分别按缺失均为事件和均非事件给出每臂率的上下界。匹配或控制失败时只报告相应可识别的差值。先通过普通设备正对照，再判断哪种竞争预测被数据排除。

## 精确复算

~~~bash
python3 -E scripts/replay_feedback_validation.py
bash scripts/replay_feedback_round.sh HEAD
~~~

第一个命令在不取实测数据的情况下枚举固定的有理量。它检查代理两臂 `3/8, 131/200`，两臂校准不同所产生的代理差 `1/10`，稳健端到端区间 `[3/20,3/5]`，以及两轮联合对照 `9/20, 1/4`。实际输入固定为零后，沿输入作用的模型给出 `1/20`，保持共同原因的模型给出 `9/20`。

第二个命令从指定 Git 版本的源码建立独立工作目录，用本地固定依赖重新构建所有 Lean 模块，运行日志内有摘要的 31 个断言和全库基础依赖审计，并重跑有理数对照。需要 Lean 4.19.0 和已按 `lake-manifest.json` 检出的 `.lake/packages`。[工具链和审计要求](../LEAN_POLICY.md) · [循环计划](superpowers/specs/2026-11-26-rolling-verification-design.md)

## 论文与可核对的方法参照

| 文献 | 与本协议的关系 | 本次核对的公开材料 |
| --- | --- | --- |
| Rogan 与 Gladen（1978），*Estimating Prevalence from the Results of a Screening Test* | T129 的单臂校正对应由表观阳性率、灵敏度与特异度恢复真实阳性率。迁移到反馈实验时，两个输入臂都要核对适用的校准通道。 | 核对了 `epiR` 固定提交的校正式及输入率的可行范围。论文 DOI 作为原出处，现有材料可核对方法实现。[DOI](https://doi.org/10.1093/oxfordjournals.aje.a112510) · [校正实现](https://github.com/cran/epiR/blob/0458e11091a6e6d4dd8091b074a8d6086ea4d5a9/R/epi.prev.R#L16-L35) · [读数越界检查](https://github.com/cran/epiR/blob/0458e11091a6e6d4dd8091b074a8d6086ea4d5a9/R/epi.prev.R#L108-L126) |
| Imai、Tingley 与 Yamamoto（2013），*Experimental Designs for Identifying Causal Mechanisms* | 为 T129 提供普通实验设计对照。直接设置中介与鼓励参与者改变中介所需的识别条件不同。若只设置练习或请求输入，应另记实际中介怎样变化。 | 核对了作者维护的 `mediation` 包的正式书目、完全操纵中介的并行实验和鼓励设计的文档。其识别结论针对相应的设计与效应量。[DOI](https://doi.org/10.1111/j.1467-985X.2012.01032.x) · [并行设计](https://github.com/kosukeimai/mediation/blob/44e1146cc75f94a8df68a6c8417fd076e736d488/man/mediate.pd.Rd#L59-L76) · [鼓励设计](https://github.com/kosukeimai/mediation/blob/44e1146cc75f94a8df68a6c8417fd076e736d488/man/mediate.ped.Rd#L37-L54) |
| Keller、Bonhoeffer 与 Hübener（2012），*Sensorimotor Mismatch Signals in Primary Visual Cortex of the Behaving Mouse* | 视觉运动研究提供 T130 的普通生理参照。可用实时耦合与预录刺激比较，具体实验仍须确认实时输入和回放输入的匹配及联合读出。 | 已登记原论文书目。另查到 Znamenskiy 实验室的固定代码按 `Playback` 标记回放，并分别分析闭环和开环的运动记录。这是另一个公开的实现参照。两份资料均未在本轮用于复算 T130 的联合事件。[DOI](https://doi.org/10.1016/j.neuron.2012.03.040) · [实验室回放分类](https://github.com/znamlab/cottage_analysis/blob/cdbb2e15c16e4975d7b43cc2fea3ad72b4b56cc6/cottage_analysis/summary_analysis/get_session_list.py#L73-L84) · [分条件读出](https://github.com/znamlab/cottage_analysis/blob/cdbb2e15c16e4975d7b43cc2fea3ad72b4b56cc6/cottage_analysis/summary_analysis/rs_stats.py#L159-L183) |
| Lopes 等（2021），*Creating and Controlling Visual Environments Using BonVision* | 用光电二极管检测屏幕实际变化，并以同一硬件时钟记录触发和送达。该方法可用于比较两臂实际延时和漏发，而输入生效应由读出确认。 | 核对了 eLife 正式版本的结果、图 4 和方法。作者在 60 Hz 装置上测得闭环延时 `35.26 ± 13.07 ms`，另比较预载和流式回放的丢帧。这些数字只约束论文的装置。[DOI](https://doi.org/10.7554/eLife.65541) · [出版方固定全文 XML](https://github.com/elifesciences/elife-article-xml/blob/fd1dc838111d3af28d71e6f13c0caffc8af6e366/articles/elife-65541-v3.xml) |

前三篇的期刊或作者全文入口未能下载。BonVision 全文 XML 的 SHA-256 为 `b47c5328a07683724fe875c80034b6cc9c5afc96e39232da6975c8c33538b1d4`。

## 跨周期证据

| 资料 | 可复核结果 | 经验归因界限与重启条件 |
| --- | --- | --- |
| 公开词语回忆记录和 Piper 通灵记录 | 43 个实际会话均在回忆前记录目标组，报告所述生成时序有别。Piper 记录保留可核查的普通消息线索。 | 要检验回传需预定读出和准确记录生成时间，并有两段实际输入与中介设值。历史对照还需完整试次及消息排除。[F1 资料](../ResearchLogs/2026-11-26-ROLLING-FEEDBACK-CASE-VERIFICATION.md) |
| OpenNeuro `ds007921` 修行校准试点 | 固定提交、事件清单与 39 个区块可复算。部分 `role` 标记指的是区块在会话中的对照用途。 | 缺独立中介真值及对照。影像接口还需取得实际文件和事前固定的读出，顺序与生理影响需受控。[F2 资料](../ResearchLogs/2026-11-26-WP-F2-PROXY-AND-ROBUST-INTERVAL.md#公开资料核查) |
| Crookes 重复观测及 Mind Influence Lab | 找到可定位的记录装置、计时、实时与预取记录规则及公开字段。 | 两项均缺同试次两轮输出、实际送达输入、匹配回放和独立分配的记录，暂止于协议核查。[F3 资料](../ResearchLogs/2026-11-26-WP-F3-MATCHED-FEEDBACK.md#公开材料的停止点) |

当前能复验的是数学模型、合成对照和上述公开记录核查。把第 3 条与第 4 条推进到物理经验结论，需要在同一个可复验实验中获得记录和竞争预测所需的接口。[七项最终目标](GCT_FINAL_CLAIMS.md)


## 三个写入请求的增量核验

同一低层背景中预先固定三个请求及分层，用各臂同试次四格核验共同返回函数。逐对通过只说明各臂对分别可构造相容联结。T136 的三臂不等式可在三组共同记录下暴露逐对核验遗漏的冲突。比较时同时覆盖各项事件率与独立监测给出的例外上界。[三臂判据和反例](../ResearchLogs/2026-11-26-WP-T3-THREE-ARM-EXCLUSION.md)
