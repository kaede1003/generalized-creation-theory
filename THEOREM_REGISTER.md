# 定理登记册

**研究主命题的「已验收」数为 122（本地验收）。** 数学首版冻结于 107 项，续研加入 T119–T133。基础设施冒烟用例单独记录。[T131–T133 收敛报告](docs/GCT_OPERATIONAL_CONVERGENCE.md)[T130 自身回传与独立回放](ResearchLogs/2026-11-26-WP-F3-MATCHED-FEEDBACK.md)[T129 代理与稳健区间](ResearchLogs/2026-11-26-WP-F2-PROXY-AND-ROBUST-INTERVAL.md)[T128 两段反馈锐界](ResearchLogs/2026-11-26-WP-F1-TWO-STAGE-FEEDBACK.md)[T127 跨时联合轨迹](ResearchLogs/2026-11-26-WP-O3-SYNCHRONIZED-TRAJECTORY.md) · [T126 联合记录森林判据](ResearchLogs/2026-11-26-WP-O2-JOINT-RECORD-FOREST.md) · [T125 个体记录与有限联合律](ResearchLogs/2026-11-25-WP-O1-JOINT-RECORD-IDENTIFIABILITY.md) · [T124 共同转移与完整轨迹](ResearchLogs/2026-11-25-WP-C3-PROJECTIVE-TRAJECTORY.md) · [T123 多尺度共同初态](ResearchLogs/2026-11-25-WP-C2-PROJECTIVE-INITIAL-LAW.md) · [T122 条件预测增益](ResearchLogs/2026-11-25-WP-C1-CONDITIONAL-BRIER.md) · [T121 无限尺度快照](ResearchLogs/2026-11-25-WP-L3-SNAPSHOT-COMPACTNESS.md) · [T120 无限时间轨迹](ResearchLogs/2026-11-25-WP-L2-INFINITE-TRACE.md) · [T119 可数状态轨迹](ResearchLogs/2026-11-25-WP-L1-COUNTABLE-TRACE.md) · [数学首版总报告](docs/RESEARCH_DELIVERY.md) · [冻结复验](ResearchLogs/2026-11-25-WP-R1-MATHEMATICAL-V1.md) · [数学首版验收范围](docs/MATHEMATICAL_CORE.md) · [T118 机制对照](ResearchLogs/2026-11-25-WP-P1-MECHANISM-COMPARISON.md) · [T117 共同历史](ResearchLogs/2026-11-25-WP-I3-INTEGRATED-HISTORY.md) · [T116 共同生成](ResearchLogs/2026-11-25-WP-I2-INTEGRATED-GENERATION.md) · [T115 确定性轨迹](ResearchLogs/2026-11-25-WP-I1-DETERMINISTIC-TRACE.md) · [T114 共同转移](ResearchLogs/2026-11-25-WP-U2-CONTROLLED-COUPLING.md) · [T113 共同源态分布](ResearchLogs/2026-11-25-WP-U1-OBSERVATION-COUPLING.md) · [快照与分叉交付](docs/SNAPSHOT_BRANCHING.md) · [T107 基础验收](ResearchLogs/2026-11-25-WP-11-BASELINE-107.md) · [历史声明源码映射](ResearchLogs/2026-11-25-WP-00-LEGACY-REPLAY.md)

| 编号 | 候选命题与数学范围 | 来源线索 | 需要审查的边界 | 当前状态 |
|---|---|---|---|---|
| GCT-T001 | 联合读出在可达像上的唯一表示与解码；精确恢复需要读出能区分目标状态 | LEG-03 UniversalInput | 各读出分别可达不等于组合可达；源态、约束、可达像非空 | 历史声明已隔离复验 |
| GCT-T002 | 局部钟读数恢复目标；重参数化保序需要方向条件 | LEG-03 RelationalClock、Reparametrization | 周期钟相位碰撞；参数双射未必保序；不能推出物理时间起源 | 历史声明已隔离复验 |
| GCT-T003 | 有限观察纤维大小在指定层级映射下的单调关系 | LEG-02 EntropyOrder | 严格性要求实际损失可区分状态；区别信息歧义与热力学熵 | 历史声明已隔离复验 |
| GCT-T004 | 层级降级的因子分解条件；全局可逆与严格信息损失的相容性 | LEG-01 Factorization、LocalLayers | 高层冲突纤维；严格损失与逐层恢复同一完整输入不能混用 | 历史声明已隔离复验 |
| GCT-T005 | 明确因果顺序与闭环更新下的轨迹和前缀一致性 | LEG-01 Branching；LEG-02 Feedback | 即时循环可能无解或多解；同观测不保证同未来；不自动推出现实因果律 | 历史声明已隔离复验 |
| GCT-T006 | 分支不变量的继承条件，区分允许分支、实际分支与合流 | LEG-01 Actuality、Branching | 允许多个历史不等于发生多个历史；若不保存历史，分支可以合流 | 历史声明已隔离复验；泛化见 T021、T023、T040 |
| GCT-T007 | 给定内部状态、反馈与损失，研究稳定性和收敛 | 应用阶段 | 构造振荡、局部稳定但不全局稳定等反例 | 候选 |
| GCT-T008 | 给定观察和先验，区分可识别隐藏状态与不可辨识成分 | 应用阶段 | 比较可观测等价状态；不把数学信息通道假定当作现实跨人通道 | 候选 |
| GCT-T009 | 明确状态实现、控制律和约束后研究可达性 | 应用阶段 | 初态不可行、控制受限、守恒量阻止可达；现实能力需要独立证据 | 候选 |
| GCT-T010 | 区分多分支共同规律、实际性与统一模型的可区分预测 | 分支宇宙阶段 | 同一观察可对应不同理论；允许解释不等于物理存在 | 候选 |
| GCT-T011 | 目标量恰在每个有限动作词响应类上恒定时唯一经响应商分解 | WP-03；docs/MINIMAL_SOURCE_STATE.md | 识别能力依赖选定作用和观察，解码器定义于已实现的响应类 | 已验收（本地） |
| GCT-T012 | 目标在钟读数纤维上恒定，当且仅当在已实现读数上有唯一解码器 | WP-04；docs/EMERGENT_TIME.md | 相位可能丢失圈数，真实循环排除逐边严格递增的钟 | 已验收（本地） |
| GCT-T013 | 候选读出对所有有限动作序列守恒，当且仅当对每个原始动作守恒 | WP-07；docs/GENERALIZED_ENERGY.md | 可逆性不保证指定读出守恒，边界通量见 GCT-T027 | 已验收（本地） |
| GCT-T014 | 多类实现关系恰在每个类别与源态纤维有唯一值时可表示为唯一函数的精确图 | WP-10；docs/UNIFIED_REALIZATION.md | 单类可达不保证联合可达，联合读数也可能无法识别源态 | 已验收（本地） |
| GCT-T015 | 合法域上有限全作用的恒等、复合及闭包 | WP-02；docs/RESEARCH_ARCHITECTURE.md | 单标签族对复合可能不闭合，重置可能不可逆；偏作用和关系另需域条件 | 已验收（本地），远端 CI 待运行 |
| GCT-T016 | 等长控制历史保持低层读数等价，当且仅当每个提升动作保持纤维、且同一高层状态的单步读数与控制无关 | H16；WP-08 跨层耦合 | 只量化指定控制提升；单步不可见可能延迟显现 | 已验收（本地，有限时域） |
| GCT-T017 | 给定 WP-01 的布尔模型，存在两合法状态，动作 `true` 从前者转移到后者且读出不同 | WP-01，新构造 | 矛盾约束导致合法域为空，常值读出掩盖状态变化 | 已验收（本地），远端 CI 待运行 |
| GCT-T018 | 有限样本中因子化粗粒化的纤维大小及等号判据 | WP-05，新证明 | 重复按项计数，可逆动力学下不保证单调 | 已验收（本地） |
| GCT-T019 | 层级降级相容性可复合，且相容路径在已实现的上层读数上一致 | WP-06，新证明 | 未实现的读数可有不同扩展；局部可逆不保证源态可恢复 | 已验收（本地） |
| GCT-T020 | 固定旧状态，更新与观察均分离相关差异时，下一步输出差异等价于有效命令差异 | WP-08，新证明 | 更新或观察可抹去差异；瞬时固定点问题另论 | 已验收（本地） |
| GCT-T021 | 单步保持的谓词沿任意有限分支继承；同终点等价于在任一共同后缀下同终点 | WP-09，新证明 | 需分支起点满足谓词；空后缀用于识别当前完整状态 | 已验收（本地） |
| GCT-T022 | 生成动作恰在保持联合读出等价时，才唯一下降为已实现读数上的更新 | WP-06 联合观察，新证明 | 同读数不同后继阻止下降；未实现读数无源见证 | 已验收（本地） |
| GCT-T023 | 保持读数纤维的动作使投影合流延续到任意共同后缀 | WP-09 投影分支，新证明 | 只辨认因子化目标；不稳定读出会再分歧 | 已验收（本地） |
| GCT-T024 | 三位共享模型中联合读数 (b,n) 可达恰当 n∈{w(b),w(b)+1} | WP-10 基础模型集成 | 联合读出承载该更新，守恒标签仍不可识别 | 已验收（本地，有限模型） |
| GCT-T025 | 局部钟恰在每个共有状态上给出同一读数时唯一拼合至已出现状态 | WP-04 分支钟，新证明 | 单位步数可在合流处冲突，兼容域只含已出现状态 | 已验收（本地） |
| GCT-T026 | 增加二值观测不增加经验最优判错数，等号恰在两个子样本有共同最优预测时成立 | WP-05 有限概率，新证明 | 同分母归一化为经验 0–1 风险；允许空子样本和并列 | 已验收（本地） |
| GCT-T027 | 单步带边界通量的平衡等价于全体有限演化的总账平衡 | WP-07 转换账本，新证明 | 通量在每步实际前状态求值，量采用有符号整数 | 已验收（本地） |
| GCT-T028 | 最大分量代价下联合增益界等价于各分量的共同界，相容复合的上界相乘 | WP-10 稳定性，新证明 | 需同一中间代价；函数总且单值仍可能无全域有限乘法增益 | 已验收（本地） |
| GCT-T029 | 二值目标经两组细分的条件 Shannon 熵不增加，等号恰为一组权重零或两组条件概率相同 | WP-05 条件熵，新证明 | 固定正概率粗事件，以自然对数计量；零权重项忽略 | 已验收（本地） |
| GCT-T030 | 二值条件 Shannon 熵经任意有限组细分后非增，等号恰在正权重组的概率均等于合并概率时成立 | WP-05 有限多组，新证明 | 权重非负且总和 1，零权重组不约束等号 | 已验收（本地） |
| GCT-T031 | 有限多类条件 Shannon 熵经细分后非增，等号恰在各正权重组的概率向量与合并分布相同时成立 | WP-05 多类目标，新证明 | 有限结果集与归一化非负概率，零权重组可忽略 | 已验收（本地） |
| GCT-T032 | 偏作用词复合成功恰在前段产生后段可接受的中间状态时成立 | WP-02 偏作用，新证明 | 每段各自有定义仍可能无法复合；同输入至多一个后继 | 已验收（本地） |
| GCT-T033 | 关系式动作词的可达关系按共享中间态复合，偏作用可嵌入其图 | WP-02 关系式作用，新证明 | 只要求存在成功路径，单一终点仍可伴随失败分支 | 已验收（本地） |
| GCT-T034 | 关系投影边能由任意给定代表精确提升，恰当同读数状态有相同的后继读数集合 | WP-06 关系式降级，新证明 | 不稳定纤维可在投影中制造虚假可达路径 | 已验收（本地） |
| GCT-T035 | 区域外自然数等级逐步严格下降且区域闭合时，任何足够长的运行都进入稳定区域 | WP-08 长期稳定性，新证明 | 区域收敛仍允许状态内部变化；零等级需落在目标内 | 已验收（本地） |
| GCT-T036 | 同一有限模型的指标响应完全相同，但一种模式固定、另一种持续变化 | WP-A1 数学对照，新证明 | 所需辅助读出及采样时刻显式指定，经验对应待验证 | 已验收（本地，有限模型） |
| GCT-T037 | 相同被动关联可来自共同因素或直接通道，固定共同因素的成对干预可区分该有限模型 | WP-A2 数学对照，新证明 | 因素若随干预变化可复制直接观测；经验对应待验证 | 已验收（本地，有限模型） |
| GCT-T038 | 在布尔遮蔽模型中，已标定的两路读出能恢复目标位 | WP-A3 数学对照，新证明 | 每条通道单独使用均不可恢复，两种偏置均允许且未标定时联合读数也不可恢复 | 已验收（本地，有限模型） |
| GCT-T039 | 固定采样表下，任意布尔信号的目标值可恢复当且仅当目标被采到，完整恢复当且仅当采样表满射 | WP-A4 离散采样，新证明 | 逐点无噪声采样，完整覆盖仍可能因未知对齐而无法恢复，受限信号族可减少覆盖 | 已验收（本地） |
| GCT-T040 | 历史目标可经现态和记录恢复，当且仅当联合读数相同的历史具有相同目标 | WP-A5 历史恢复，新证明 | 现态可算出的补录不增加信息。记录固定时，确定性推进使可恢复目标的范围只能缩小或保持 | 已验收（本地） |
| GCT-T041 | 单步势降低受成本约束，当且仅当整串动作的势降低受累计成本约束。二容器模型具有精确的守恒、方向和预算判据 | WP-A6 成本与可达性，新证明 | 成本在实际前状态求值，二容器判据限定为单向单件动作和按尝试计费 | 已验收（本地） |
| GCT-T042 | 独立强制完整取值时，受控读数相同当且仅当返回规律相同。布尔配对对照刻画返回值分别依赖哪项输入 | WP-A7 受控双向耦合，新证明 | 强制只改高层状态。自然写入、旁路与部分采样可留下歧义 | 已验收（本地） |
| GCT-T043 | 三格周期 Poisson 源可实现当且仅当总和为零。闭合交换中不限幅的单步目标动量可达当且仅当总动量相同 | WP-A8 周期势与交换，新证明 | 有理数三格模型。势只能确定到全局常数，限幅后总动量相同仍可能不可达 | 已验收（本地，有限模型） |
| GCT-T044 | 两个有限分支模型对所有观测事件的概率相同，当且仅当每个读数的原像权重之和相同 | WP-A9 有限观测概率，新证明 | 单次读出与完整事件族。相同支持不保证相同概率，额外读出可区分原先等价的模型 | 已验收（本地） |
| GCT-T045 | 细化恰等价于实际读数间的唯一降级。任意索引族的联合读出是最小共同细化 | WP-06 观察信息序，新证明 | 固定同一源域。未实现值的整体延拓可缺失，同信息允许不同编码 | 已验收（本地） |
| GCT-T046 | 实际细读数为商映射时，静态细化和粗读出连续等价于存在唯一连续相容降级 | WP-10 连续因子化，新证明 | 使用子空间拓扑，检验所有目标上的连续下降刻画商映射。两个读出分别连续仍可能无法连续降级 | 已验收（本地） |
| GCT-T047 | 任意索引族有最大共同粗化，且其等值类恰为单路同读数边生成的有限链连通类 | WP-06 公共信息，新证明 | 固定同一源域。联合读出可恢复完整信息时，公共读出仍可能恒定 | 已验收（本地） |
| GCT-T048 | 逐路相容保证确定动作在联合与公共读出上相容，也保证关系动作在公共读出上相容 | WP-06 观察动态相容，新证明 | 关系式联合相容还需同一个后继匹配各路读数，单路可达集合相同无法排除联合差异 | 已验收（本地） |
| GCT-T049 | 完整有限动作响应是保留原读出且与每个动作相容的最小细化 | WP-06 最小动态细化，新证明 | 总确定作用。跨有限模型无统一的固定截断长度，完整响应也可能丢失源态信息 | 已验收（本地） |
| GCT-T050 | 对 `n` 个合法状态、`c` 个初始读数类，检查长度至 `n-c` 足以确定完整响应。可区分状态有长度至多 `n-2` 的区分词，且该界可达到 | WP-06 有限区分长度，新证明 | 总确定动作和有限合法域，动作类型可无限，长度约束与试验数量各自计算 | 已验收（本地） |
| GCT-T051 | 可枚举动作和可判等读数下，有界搜索返回有效区分词。覆盖与长度充足时，空结果等价于完整响应相等 | WP-06 有限区分器，新证明 | 搜索结果依赖给定动作列表和长度。允许重复项，算法按枚举顺序返回 | 已验收（本地） |
| GCT-T052 | 任意关系动作存在保留原读出的最小逐步相容细化。有限终点响应自身相容恰当它能确定该细化 | WP-06 关系式细化，新证明 | 有限动作词的终点集合可等价而后继无法逐步匹配。给定读出与动作标签 | 已验收（本地） |
| GCT-T053 | `n` 个状态与 `c` 个初始读数类的关系模型，逐步后继分区细化在至多 `n-c` 轮达到最小相容细化 | WP-06 有限分支轮数，新证明 | 动作标签可无限。含死锁链达到上界，常值读出仍可能细化 | 已验收（本地） |
| GCT-T054 | 状态表和动作表完整、边可由布尔函数计算且读数可判等时，有限后继匹配判定器给出最小相容细化的等值判定 | WP-06 有限关系判定器，新证明 | 状态表允许重复项。缺状态、缺动作或提前停止均可能误合并，缺状态也可能造成误分开 | 已验收（本地） |
| GCT-T055 | 若每个状态在每个动作下只有有限后继，则每个有限深度都匹配，当且仅当两状态属于同一最小相容类 | WP-06 有限后继，新证明 | 状态与动作类型均可无限。有限后继仍可能没有统一有限深度。无限后继可使由各轮匹配推出整体相容的方向失效 | 已验收（本地） |
| GCT-T056 | 两个有限分支模型对所有二值成对事件的概率相同，当且仅当两项边际为真的概率和两位相等的概率分别相同 | WP-A9 成对观察，新证明 | 权重归一化，允许任意依赖。两项边际相同仍可有不同联合分布，三项统计各自不可普遍省略 | 已验收（本地） |
| GCT-T057 | 有限状态的受控概率转移中，所有同读数状态对的一步读数分布相同，当且仅当它们对每条共同的有限动作与读数轨迹有相同概率 | WP-09 概率投影，新证明 | 指定马尔可夫转移和动作序列。后继读数支持相同仍可能分歧，充分方向需一步条件对所有同读数状态对成立 | 已验收（本地） |
| GCT-T058 | 有限状态的受控概率转移中，按同动作进入各类的总概率逐轮细化，至多 `n-c` 轮得到保留原读出的最粗相容分区 | WP-09 概率相容细化，新证明 | `n` 为状态数，`c` 为初始类数。有限轨迹同分布仍可在细化后分开 | 已验收（本地） |
| GCT-T059 | 状态动作完整编号、转移行是归一化有理数且读数可判等时，精确有理数布尔判定器与对应实数模型的最粗概率相容分区一致 | WP-09 可执行概率判定，新证明 | 转移表需非负。每轮精确对应，`n−1` 轮足以判定，提前停止可能误合并 | 已验收（本地） |
| GCT-T060 | 在给定有限状态和动作的概率模型中，一步读数相容当且仅当任意公开历史控制器保持同读数起点的有限反馈轨迹同分布 | WP-08 概率反馈，新证明 | 共享公开前缀及动作选择规律。控制器若直接依赖隐藏状态，分别相容的动作也可区分同读数起点 | 已验收（本地） |
| GCT-T061 | 有限状态概率模型中的实值状态量对任意固定有限动作序列期望守恒，当且仅当每个动作在每个状态上保持一步期望 | WP-07 期望守恒，新证明 | 转移行非负且归一化。每条正概率转移保持量是充分条件，公平分支表明其逆向可失败 | 已验收（本地） |
| GCT-T062 | 有限概率模型中，均值与二阶矩在任意起点的所有固定有限动作序列上都守恒，当且仅当每条正概率转移保持原量 | WP-07 二阶矩，新证明 | 转移行非负且归一化。即使量值均非负，只要求其中一项仍不足以保证逐分支守恒 | 已验收（本地） |
| GCT-T063 | 在有限受控概率模型中，任意有限阶段规则序列都保持终点期望，当且仅当每个动作在每个状态上保持一步期望 | WP-07 状态依赖期望守恒，新证明 | 每阶段可依据当前完整状态给出归一化动作分布。固定混合可掩盖单动作偏移 | 已验收（本地） |
| GCT-T064 | 有限受控概率模型中，所有有界历史策略与停止规则保持停止读数的期望，当且仅当每个动作在每个状态保持一步期望 | WP-04 有界历史停止，新证明 | 在抽取下一步前作决定，策略只依赖当前状态和已发生历史。事后选择可改变期望 | 已验收（本地） |
| GCT-T065 | 所有有界历史策略与停止规则下，停止存量的期望等于起始存量加累计通量的期望，当且仅当每个动作在每个状态满足一步期望平衡 | WP-07 有界停止通量，新证明 | 有限受控转移，通量按实际动作、前态及后继计入。正概率转移逐条平衡是充分条件，公平零通量反例否定其必要性 | 已验收（本地） |
| GCT-T066 | 一步残差期望为零时，停止时累计残差的平方期望等于逐步残差平方和的期望。所有有界规则的累计残差平方期望为零，当且仅当每条正概率转移逐条平衡 | WP-07 有界停止残差，新证明 | 有限受控模型。恒等式依赖一步零均值。统一零值判据可取一步点质量策略，无需另加均值前提 | 已验收（本地） |
| GCT-T067 | 所有同读数状态对在每个动作下的下一读数和单步通量联合分布相同，当且仅当它们在任意共同公开策略和有界停止规则下的停止读数与累计通量联合分布相同 | WP-09 停止通量投影，新证明 | 规则可读公开动作、读数、通量前缀及当前读数。原读数轨迹与单步通量边际分别相同仍可丢失联合信息 | 已验收（本地） |
| GCT-T068 | 保留原读数的最粗联合通量相容划分，可由按后继类和通量标签汇总概率的细化在至多 `n−c` 轮达到 | WP-09 联合通量细化，新证明 | `n` 为状态数，`c` 为初始读数类数。动作与通量类型可无限。三状态倒数模型达到界 | 已验收（本地） |
| GCT-T069 | 完整编号的有限状态动作模型中，精确有理数判定器的各轮结果等价于实数联合通量细化，默认深度判定最粗相容划分 | WP-09 可执行联合通量判定，新证明 | 概率行非负且归一。通量标签只需可判等。两个边际相同且联合概率仅差 `10⁻²⁰` 时仍可区分 | 已验收（本地） |
| GCT-T070 | 联合通量相容恰好允许唯一的精确商转移。商上的公开有界停止可重放原模型的终点联合分布 | WP-09 联合通量商转移，新证明 | 每次同时抽取后继类和通量。通量类型可无限。同一商边可有多种正概率通量 | 已验收（本地） |
| GCT-T071 | 精确细商的联合转移按粗类重新汇总，逐行等于直接汇总。粗层相容时，两级商核等于直接商核，且给出相同的公开有界停止结果 | WP-09 联合通量商复合，新证明 | 细划分细化粗划分，投影保留通量标签。细层相容和两个边际相同仍不足以得到第二级商核 | 已验收（本地） |
| GCT-T072 | 状态与通量联合投影在同粗状态上给出相同转移行时，满射下存在唯一精确粗核。标签映射在相关正概率更新上保持加法时，可重放映射后的有界停止结果 | WP-09 状态与通量同步映射，新证明 | 公共历史和初始累计值须对应。一步投影精确仍不足以支持非加性累计映射 | 已验收（本地） |
| GCT-T073 | 实际账目残差能从已实现的粗边记录唯一恢复，当且仅当同记录转移之间的存量变化之差等于通量之差 | WP-07 粗账残差恢复，新证明 | 可恢复残差时，原过程的有界停止平方期望可用解码残差计算。粗账逐条平衡和细账期望平衡仍可能掩盖细层逐条失衡 | 已验收（本地） |
| GCT-T074 | 联合粗核精确且正概率边的残差可解码时，可在粗核上重放公开有界停止的累计残差期望，包括二阶矩 | WP-07 粗核账目重放，新证明 | 公开历史保留通量标签，累计量单独加残差。同一粗边隐藏不同残差时，单一确定残差可能无法同时匹配细层均值和二阶矩 | 已验收（本地） |
| GCT-T075 | 同粗类起点的后继类、公开通量标签和残差联合转移行一致，当且仅当存在唯一精确商核。联合抽样可重放公开有界停止的终点读数与累计残差联合分布 | WP-07 随机残差，新证明 | 控制器只读公开历史。公开联合转移和残差边际即使各自相同，也可能缺少精确商核 | 已验收（本地） |
| GCT-T076 | 每个公开转移格上的加权零至二阶残差矩相同，当且仅当所有按格选系数的单步二次测试期望相同。该条件足以重放公开有界停止下累计残差的二次函数期望 | WP-07 残差矩重放，新证明 | 二次函数的系数可依终点读数。单步残差的整个边际与各格二阶矩均相同，仍可能在公开停止后得到不同的二阶矩 | 已验收（本地） |
| GCT-T077 | 固定二值回传通道能由低层分布唯一确定高层分布，当且仅当两种高层状态的返回概率不同 | WP-08 二值概率回传，新证明 | 逆公式依赖通道概率。各干预若改变通道，高层分布差异可以被掩盖，也可以在高层分布相同时产生低层差异 | 已验收（本地） |
| GCT-T078 | 固定有限回传通道能从低层分布唯一确定任意高层分布，当且仅当唯一映为零的零和有符号扰动是零向量 | WP-08 有限概率回传，新证明 | 对整个高层概率单纯形量化。通道行两两不同仍可能把不同高层混合映成相同低层分布 | 已验收（本地） |
| GCT-T079 | 指定高层量的期望能在所有实际低层分布上唯一解码，当且仅当该量与每个被通道消去的零和扰动的加权和为零 | WP-08 高层期望识别，新证明 | 固定有限通道。完整高层分布不可识别时，某个状态或状态集合的概率仍可识别 | 已验收（本地） |
| GCT-T080 | 固定有限通道下可识别的高层期望，恰能表示为某个实值低层评分的期望 | WP-08 低层评分表示，新证明 | 同一个评分须匹配所有条件转移行。即使高层量在 `[0,1]` 内，也可能需要区间之外的低层评分 | 已验收（本地） |
| GCT-T081 | 有限转移关系存在沿每条边严格递增的全局自然数钟，当且仅当没有非空路径返回起点 | WP-04 全局因果钟，新证明 | 严格前驱数小于状态总数。无环关系也可能无法每边恰加一。无限无环关系可能无严格自然数钟 | 已验收（本地） |
| GCT-T082 | 根状态能到达全部状态时，存在唯一根值为零且逐边恰加一的自然数钟，当且仅当从根到同一终点的所有路径长度一致 | WP-04 固定步长因果钟，新证明 | 容许无限状态与动作。去掉根可达性时，根路径一致仍可缺少全局钟，或者无法保证唯一性 | 已验收（本地） |
| GCT-T083 | 严格自然数钟存在，当且仅当到达每个状态的有限路径长度有上界。最长路径长度给出逐点最小的严格钟 | WP-04 最小严格钟，新证明 | 路径可从任意状态出发，允许空路径。上界可随终点变化。无限无环关系可能在一个终点有任意长的路径 | 已验收（本地） |
| GCT-T084 | 固定有限回传通道下，给定正概率读数后的高层后验期望可由完整低层分布识别，当且仅当似然加权的目标有实值低层评分表示 | WP-08 后验期望识别，新证明 | 匹配评分期望后除以所给读数的概率。概率为零时加权分子也为零，后验分布只在正概率读数上定义 | 已验收（本地） |
| GCT-T085 | 对同一三值高层状态作两次条件独立的二值读取，成对分布能唯一识别先验，当且仅当三个状态的真值概率两两不同 | WP-08 成对二值回传，新证明 | 固定相同的读取通道。复制第一次读数或两次各自重抽高层状态可能保留单次歧义 | 已验收（本地） |
| GCT-T086 | 保留同一个有限高层状态作 `m` 次条件独立二值读取时，两个先验的完整读数分布相等，当且仅当条件真值概率的第 `0` 至第 `m` 阶矩相等 | WP-08 多次二值回传，新证明 | 每次使用同一固定通道。两次读数分布即使相同，三次也可区分先验。条件边缘相同的依赖读数可能丢失二阶矩 | 已验收（本地） |
| GCT-T087 | 同一有限高层状态的 `m` 次条件独立二值读取能唯一识别整个先验，当且仅当各状态的条件真值概率两两不同且状态数至多为 `m+1` | WP-08 先验识别最少读取次数，新证明 | 非空域且偏置两两不同时，最少读取次数为状态数减一。两个状态的偏置重合时，任意有限次数都有同分布的不同点先验 | 已验收（本地） |
| GCT-T088 | 固定通道上，`m` 次同状态条件独立二值读取能识别各条件真值概率类的总质量，当且仅当不同真值概率的个数至多为 `m+1` | WP-08 偏置类质量识别，新证明 | 同一偏置类的内部质量可改变而保持任意长度的完整读数分布。次数不足时，不同类质量也可能对应同一完整分布 | 已验收（本地） |
| GCT-T089 | 两个模型的偏置并集大小至多为 `m+1` 时，`m` 次同状态条件独立二值读取的完整分布相等，等价于加权偏置分布相等 | WP-08 跨通道偏置分布比较，新证明 | 允许不同隐藏状态域和通道。加权偏置分布相等时任意长度的读数分布相等。每个模型只有两个偏置时，仍可出现两次读数完全相同的不同模型 | 已验收（本地） |
| GCT-T090 | 各模型至多有 `d` 个偏置时，`m` 次读取能统一比较任意两个模型的加权偏置分布，当且仅当 `2d ≤ m+1` | WP-08 跨通道统一读取阈值，新证明 | `d≥1` 时最少为 `2d−1`。等距交错偏置和归一化二项式权重在所有更短长度上给出相同读数分布，但加权偏置分布不同 | 已验收（本地） |
| GCT-T091 | 已知有限偏置上，各偏置类总质量的误差至多为矩误差上界乘以该类拉格朗日多项式的绝对系数和 | WP-08 矩反演稳定性，新证明 | 已有两偏置实例达到该界。允许偏置任意接近时，即使所有阶矩误差都任意小，某类质量误差仍可为一 | 已验收（本地） |
| GCT-T092 | 固定通道下，完整读数分布的总变差控制读取长度以内的每阶矩误差，并在 `m+1≥d` 时控制各偏置类的质量误差 | WP-08 读数分布稳定性，新证明 | `d` 是不同偏置个数。类质量界含目标类的绝对系数和。一次读取的正例可取等，读取长度不足时总变差为零也可对应不同类质量 | 已验收（本地） |
| GCT-T093 | 不同偏置至少相隔 `γ>0`，且 `m+1≥d` 时，每个偏置类的质量误差至多为完整读数分布的总变差乘以 `(2/γ)^(d−1)` | WP-08 分离度稳定性，新证明 | `d` 是不同偏置个数。该系数可以有余量；两偏置反例表明统一系数至少需要随间隔按 `1/γ` 增长 | 已验收（本地） |
| GCT-T094 | 对 `d≥2` 个已知偏置和恰好 `d−1` 次读取，将类质量误差统一控制为总变差乘以间隔倒数的非负整数次幂时，最小指数为 `d−1` | WP-08 间隔稳定性下界，新证明 | 两个先验每次使用同一已知通道。对每个更低非负整数指数和任意固定系数，都有校准内反例。系数的最优值和更多读取时的界另需研究 | 已验收（本地） |
| GCT-T095 | 对齐状态、共用先验且逐状态偏置误差至多为 `ε≤1` 时，`m` 次读取分布的总变差至多为 `1−(1−ε)^m`，也至多为 `mε` | WP-08 校准误差传播，新证明 | 读取在给定同一状态后独立。单状态偏置 `0,ε` 可达到非线性界。仅改变先验，即使校准误差为零也可有总变差一 | 已验收（本地） |
| GCT-T096 | 对齐两个通道且读取长度足够时，参考偏置类质量误差至多为拟合分布误差加拟合先验下的校准修正，再乘目标类稳定系数 | WP-08 校准误差下的类质量恢复，新证明 | 目标类由参考通道确定。可用统一校准误差和参考偏置间隔给出显式界。两项可同时非零并取等，也各有单独不可省略的反例 | 已验收（本地） |
| GCT-T097 | 用 `N>0` 条独立完整读数序列的前 `k` 位全真频率估计第 `k≤m` 阶偏置矩 `Mₖ`，估计量无偏，方差为 `Mₖ(1−Mₖ)/N≤1/(4N)` | WP-08 有限样本偏置矩估计，新证明 | 每条序列重新抽取状态，同条序列内保留该状态。跨样本共用隐藏状态时，即使每条边缘分布正确，方差也可固定为 `1/4` | 已验收（本地） |
| GCT-T098 | `N>0` 条独立完整序列上，第 `1` 至第 `K≤m` 阶的矩估计同时误差不超过 `τ>0` 的概率至少为 `1−K/(4Nτ²)` | WP-08 前缀矩同时误差保证，新证明 | 所有频率由同一批样本计算。并集界容许不同阶数的频率相关。共享隐藏状态反例中，即使各序列边缘正确，同时成功概率也可为零 | 已验收（本地） |
| GCT-T099 | 已知 `d` 个偏置类且 `m≥d−1` 时，`N>0` 条独立同分布序列的矩估计给出全类质量误差 `τ>0` 乘各自非恒定系数绝对值之和的同时界，概率至少 `1−(d−1)/(4Nτ²)` | WP-08 有限样本类质量估计，新证明 | 每条序列独立地从同一先验抽出状态，同条序列内保留状态并条件独立读取。线性估计之和为一，单类估计可为负。保证适用于类总质量和固定校准通道 | 已验收（本地） |
| GCT-T100 | 总和为一的有符号权重截零并归一化后得到合法分布。相对任意真实分布的总绝对误差至多为原误差除以保留的正权重总和 `S`。T099 的事件同时给出修正分布的总变差界 | WP-08 有限样本分布修正，新证明 | `1/S` 可取等。原权重未归一时误差可增加。修正可使原本无偏的类质量估计有偏 | 已验收（本地） |
| GCT-T101 | 固定联合读出的可达像和全部逐点规律在重参数化下保持，当且仅当每种原有读数组合仍有代表。相对于给定先后关系，所有原先后对有效的二点规律可传到新先后对，当且仅当映射保序 | WP-04 接续 LEG-03，固定读出精确条件与方向判据 | 两个边缘值域相同仍可丢失联合读数。双射可反转次序，保序可遗漏读数。严格先后下若新参数两两可比较，保序映射不能合并不同参数 | 已验收（本地） |
| GCT-T102 | 在同一个独立重复抽样方案下，两个已知有限观测律不同时，存在事件使中点判别的两类误差都可任意小。观测律一致时，任意随机判别的两类错误率之和为一 | WP-A9 有限样本模型判别，新证明 | 事件和阈值由候选观测律给定，独立性要求作用于整条观测。复制同一观测可保持每条边缘分布并让误判固定在 `1/2` | 已验收（本地） |
| GCT-T103 | 两个已知有限观测律等权时，任意共享随机规则的平均误判率至少为 `(1−TV)/2`。逐条记录选质量较大的候选达到下界，严格比较上的错误选择概率须为零 | WP-A9 固定样本的最优平均误判率，新证明 | 比较完整观测律。平局上的随机化任意。同分布时风险 `1/2`，正支持相离恰对应零最优风险。指定事件的中点规则可有更高风险 | 已验收（本地） |
| GCT-T104 | 确定性读出粗化保持等权最优平均误判率，当且仅当同一粗读数内没有严格偏向相反模型的两条记录。风险增加量等于各粗读数组中可抵消概率差之和的一半 | WP-A9 最优风险与观测粗化，新证明 | 平局和空组不贡献损失。保留的是给定模型对的最优风险，具体的平局处理仍可能无法经粗读出表达 | 已验收（本地） |
| GCT-T105 | 两个有限观测律经共享随机通道后，保持等权最优平均误判率，当且仅当没有一个输出能以正概率收到严格偏向相反模型的输入。误判率增加量等于按通道权重计算的逐输出可抵消概率差之和的一半 | WP-A9 最优风险与随机读出，由 T104 推广 | 按声明的有限载体求和。共用通道是关键前提，两模型各用一个通道时风险可能下降 | 已验收（本地） |
| GCT-T106 | 共享有限随机通道的最小非负总变差收缩系数是所有行对的总变差最大值。系数为正时由一对点分布达到。系数严格小于一，当且仅当每对通道行都有共同的正概率输出 | WP-A9 通道的统一判别界，Dobrushin 收缩系数 | 输入载体非空。重叠图连通时仍可能有两行完全不重叠，各对可以在不同输出上重叠 | 已验收（本地） |
| GCT-T107 | 固定的有限概率通道能唯一识别所有先验，当且仅当输出总变差对输入总变差有统一的正比例下界。线性左逆的列绝对值和给出误差放大界 | WP-08 与 WP-A9，连接 T078 与 T106 | 比较完整有限分布。所有通道行均为正且彼此不同，仍可能使两个总变差为一的先验输出完全相同 | 已验收（本地） |
| GCT-T108 | 循环方向的预留编号 | 循环研究 | 草稿本地暂存 | 暂存 |
| GCT-T109 | 共享原线输入史时，任意相同原线起点的分支比较保持所有前缀的原线投影，当且仅当每个合法状态对满足单步独立性 | WP-S1 快照与分叉，固定原线输入的独立性 | 可对完整原线状态或指定投影应用。仅在初始状态检查单步一致可能遗漏延迟反馈。改变原线输入也可改变原线 | 已验收（本地） |
| GCT-T110 | 带日期的多尺度快照须有共同合法见证。若一个尺度确定日期和其他读数，可用该尺度的可达性与投影值核对相容性。有限模型中，合法快照的后续响应唯一，当且仅当所有完成对长度至多 `n−2` 的动作词给出相同响应 | WP-S2 多尺度快照、后续与分支日期 | 单项可达仍可能联合不相容。粗快照的合法完成可在同一动作下分歧。`n` 为合法状态数，动作种类有限才保证待检查词的集合有限 | 已验收（本地） |
| GCT-T111 | 固定原线指令序列时，所有同原线读数起点的有限原线轨迹同分布，当且仅当每个同原线指令、同原线读数的合法状态对给出相同的下一原线读数律 | WP-S3 随机分叉与联合观测，推广固定全指令的概率投影 | 规定联合转移核与预先给定的输入史。只看原线不可区分，两线联合读数仍可不同。单一快照第一步的边缘相同可能遗漏下一步反馈 | 已验收（本地） |
| GCT-T112 | 低层初态相同且指令逐步匹配时，任意高层设值历史保持所有低层轨迹同分布，恰当返回律在每个实际设值时等于自然写入时 | WP-S4 同快照的高低层反馈，组合 T042 和 T111 | 高层可独立设值，返回规律固定。设值请求可直达返回端时，旁路能复现全部干预联合转移 | 已验收（本地） |
| GCT-T113 | 两个有限分布存在保持各自边缘且只支持共同读数一致状态对的联合分布，当且仅当两层对每个共同读数赋予相同概率 | WP-U1 共同源态分布的反向构造 | 共同读数须可判等。概率支持相同仍可能不相容。零质量纤维可处理，合法联合分布可能不唯一 | 已验收（本地） |
| GCT-T114 | 两个有限局部内核在合法共同状态上具有保留各自完整后继边缘的共同转移，当且仅当每个共同指令和合法起点的下一共同读数同分布。逐步边缘精确投影保持有限轨迹概率 | WP-U2 共同受控转移 | 运行实例另需合法初态。轨迹使用固定指令记录。三组局部成对律在各重叠同分布仍可无法共同实现 | 已验收（本地） |
| GCT-T115 | 将合法域上的确定性动作转为点质量转移后，从给定初态出发的每条有限指令与读数记录的概率，等于它与同指令词确定记录相符的指示值 | WP-I1 共用确定性与概率轨迹 | 逐步记录动作完成后的读数。终点读数相同仍可有不同前缀。可见的随机后继能产生介于零与一之间的概率 | 已验收（本地） |
| GCT-T116 | 八状态模型的两层读数恰在共享记忆一致时可以联合实现。给定共同写入分布，联合转移精确保留两侧局部轨迹，点质量写入复现确定模式，指定随机模式在正概率后继上保标签 | WP-I2 共同合法域上的确定和随机生成 | 同样合法的局部读数可因记忆相反而无法联合。单侧改动写入律会破坏转移相容。左层全部有限轨迹仍可隐藏标签 | 已验收（本地） |
| GCT-T117 | 在共享记忆模型的同一历史中，合法扩展推进记录钟，记忆读出使下一可见位条件熵降为零。读取记忆的反馈保留概率为 `3/4`，只读可见历史至多 `5/8`。从同一合法快照的续支在第三步才出现可见概率差 | WP-I3 内部钟、信息与合法分叉 | 完整终态仍可隐藏日期。控制对照限定首指令及两步评分。相反记忆阻止同日读出拼接，共享指令改变可能影响后续可见位 | 已验收（本地） |
| GCT-T118 | 共同记忆与独立重抽在固定自然两步试验下具有相同可见律。实际记忆设假与设真时，共同模型第二步读真概率为 `0`、`1`，直通模型均为 `3/4`。自然联合读出的记忆与第二可见位相等概率分别为 `1`、`5/8` | WP-P1 同一基准上的竞争机制与排除规则 | 控制隔离和读出接口决定可区分性。独立重复的假设用于批量排除界。适配该协议的公开数据未在已核对来源中找到 | 已验收（本地） |
| GCT-T119 | 可数支撑的离散概率转移中，对所有同原线读数起点及匹配原线指令的有限词，完整原线记录同分布，当且仅当对应一步原线读出律相同。可借逐行精确的原线转移复现有限记录 | WP-L1 从 T111 移除有限状态枚举 | 比较预先指定的指令词。仅核对单一快照首步可能遗漏延迟反馈 | 已验收（本地） |
| GCT-T120 | 固定初态与归一可测历史转移核在自然数时刻构成唯一的完整原线概率测度，投影到任一有限前缀等于该前缀的联合读出律。可测原线完整律相等恰等价于全部有限前缀联合律相等 | WP-L2 无限时间及观测投影 | 使用序列的积可测结构，有限前缀含时间零。逐时刻边缘可能相同而联合律不同。任意正率的几何等待反馈可使一个无限路径事件可完全区分 | 已验收（本地） |
| GCT-T121 | 紧致合法域中，日期和各层匹配纤维闭合时，带日期的无限尺度快照有共同合法见证，当且仅当任意有限尺度组都有同日期的共同合法见证 | WP-L3 T110 的有限交扩展 | 空尺度组仍需合法日期。离散自然数域中的递增阈值说明非紧致时可逐有限满足、整体无解 | 已验收（本地） |
| GCT-T122 | 在有限二元结果联合律中，增加指定读出的最佳 Brier 风险下降量等于正质量格后验概率变化的加权平方和，当且仅当这些后验均不变时，增益为零 | WP-C1 条件预测增益 | 确定读出和给定背景条件独立的随机编码均为零增益。边缘独立不能代替条件独立。概率得分改善也可发生在分类最优误判率相同的情形 | 已验收（本地） |
| GCT-T123 | 可数个非空有限离散尺度由满射逐级投影时，各层概率律相邻相容当且仅当在相容序列空间上可唯一实现。闭合法域有全质量当且仅当每层投影有全质量 | WP-C2 多尺度共同初态，推广 T121 的点态快照 | 零质量纤维用合法 Dirac 行；指定非闭域可逐层满足但无全局概率实现。唯一性相对于固定相容空间和全部坐标 | 已验收（本地） |
| GCT-T124 | 可数有限相容尺度上，局部核对每个指令和细当前状态逐行投影相容时，存在唯一共同可测转移核。固定及混合初态在同一预定指令下的完整轨迹逐层投影到指定局部路径律，并保留时刻零 | WP-C3 多尺度共同转移与完整轨迹，连接 T120、T123 | 初态相容可与单步冲突并存。公开全轨迹可无法辨识隐藏初态，新增读出可在时刻零区分 | 已验收（本地） |
| GCT-T125 | 若一个有限允许配对支撑能逐边消去度为一的端点，两侧边缘和相同的实权重在每条允许边上相同 | WP-O1 个体记录与联合律，承接 T113、T120 | 仅确定允许边上的权重。四边布尔支撑上可有两侧边缘均相同、联合总变差为一的概率律 | 已验收（本地） |
| GCT-T126 | 两侧边缘加已测允许配对的原子质量，普遍识别联合律当且仅当未测边的二部图是森林。一条幸存的环给出全已测数据相同、联合总变差为一的两份律 | WP-O2 同步补测与森林判据，推广 T125 | 量化有限允许边上的全部概率律，对固定生成器须另证反例可实现 | 已验收（本地） |
| GCT-T127 | 任意匹配的局部预定日程下，存在两个联合轨迹模型的各自完整路径律和所有同时配对律相同，但指定跨时事件概率为 1 与 0。预置共享种子与同层直接传递的观测逐种子一致 | WP-O3 跨时记录与机制不可辨识，承接 T120、T124、T126 | 实际局部动作可改变读数。等价证明适用于所给日程与接口，直接干预隐藏传递可构成新的问题 | 已验收（本地） |
| GCT-T128 | 有限总体的两段二元响应在同一类型上的差值相乘。逐类型单调时，组合风险差满足同响应质量的锐界，且保留四臂率可实现区间内任意点 | WP-F1 两段反馈，承接 T112、T118 | 单调与实际中介组合各自必要。读出匹配无法排除同层机制 | 已验收（本地及冻结复验） |
| GCT-T129 | 稳定二值校准的两臂差按灵敏度与特异度之和减一缩放。对非空结构差矩形和有界端点误差，给出精确可行区间 | WP-F2，使用 T128 有限锐性 | 校准不能迁移或系数为零时无法按公式识别。精确性针对矩形和有界差的模型 | 已验收（本地及冻结复验） |
| GCT-T130 | 自身回传与独立同分布预录两臂的两个单轮边缘均相同。指定联合事件差为第一轮方差乘第二轮响应差，两臂全律相同恰为三个退化情形 | WP-F3，使用 T120 前缀接口与既有二元返回 | 共因可匹配被动记录，隔离改设可区分指定共因，同层实现仍可匹配全部给定干预 | 已验收（本地及冻结复验） |
| GCT-T131 | 确定时间齐次的有限自治实现存在，当且仅当所有情形与时刻的未来尾序列有限。最小状态数恰为尾序列数 | WP-G1，连接 T011、T120 | 状态包括所有允许影响后续的内部变量。相同完整初态的不同轨迹不可实现 | 已验收（本地及冻结复验） |
| GCT-T132 | 预序上实测布尔标签单调一致，当且仅当存在相容的单调完整表。逐点上下界以及未测输入的歧义充要条件 | WP-G2，接续 T118、T129 | 方向约束依赖同背景与真实输入排序。空集、矛盾和不可比情形分别验收 | 已验收（本地及冻结复验） |
| GCT-T133 | 有限合法域中，每对完整状态能被某个共同动作串合流，当且仅当存在一条共同动作串让全体合流 | WP-G3，补足 T023、T035 | 存在合流输入与任意日程必然合流有不同量词。无限域有明确反例 | 已验收（本地及冻结复验） |

### GCT-T011 响应商上的恢复判据

对任意源态模型及目标函数，[`factor_response_iff`](GCT/SourceState/Response.lean) 证明目标能唯一经响应商分解，当且仅当完整响应相同的合法源态具有相同目标值。取目标为恒等即可得到源态恢复判据。主命题依赖 `Quot.sound`。实例、反例、工具链、复现命令和独立审查见 [WP-03 断点](ResearchLogs/2026-11-25-WP-03.md)。

### GCT-T012 钟读数的恢复判据

对任意状态域、内部读出及目标函数，[`decode_iff`](GCT/Time/Clock.lean) 刻画已实现读数上的唯一解码，依赖 `Classical.choice` 与 `Quot.sound`。[实例](Examples/Clock.lean) 验证相位读数对圈数的损失、加圈数后的步数恢复，以及双状态循环无严格递增的自然数钟。版本、复现命令及独立审查见 [WP-04](ResearchLogs/2026-11-25-WP-04.md)。

### GCT-T013 有限演化下的读出守恒

[`preserves_runs_iff`](GCT/Energy/Invariant.lean) 对任意合法状态域和候选读出验证有限动作序列与原始动作的守恒等价，两侧都量化所有合法状态。定理无额外基础依赖。布尔位交换守恒权重总和，却会改变第一位读出。版本、复现和审稿见 [WP-07](ResearchLogs/2026-11-25-WP-07.md)。

### GCT-T014 多类实现关系的精确函数图

[`exact_graph_iff`](GCT/Realization/Relation.lean) 对任意源态类型和依赖输出族证明，关系恰为唯一实现函数的图，当且仅当每个类别与源态上的输出纤维均恰含一值。基础依赖为 `Classical.choice` 和 `Quot.sound`。不同类型的有限实例、联合可达与隐藏位反例见 [WP-10](ResearchLogs/2026-11-25-WP-10.md)。

### GCT-T015 有限动作序列的复合

对任意 `SourceModel`、动作列表 `first`、`second` 和合法状态 `state`，`GCT.SourceModel.run_append` 证明 `run (first ++ second) state = run second (run first state)`。空序列作用为恒等，类型保证每一步的结果合法。

[布尔见证与反例](Examples/Generator.lean) 沿用 WP-01 的合法域和读出。两步复合可从任意合法初态到达高态，两个单标签均无法实现同一个状态函数，重置因碰撞而不可逆。主命题和三个具名示例定理的基础依赖均为 `[]`。见 [WP-02 断点](ResearchLogs/2026-11-25-WP-02.md) 中的版本、重现命令和审稿结论。远端 CI 尚未运行于本地提交。

### GCT-T016 跨层控制的有限时域可见性

[`equal_length_outputs_iff`](GCT/Causality/Coupling.lean) 验证给定投影和控制提升时，任意读数相同的初态在任意等长控制词下仍同读数，恰等价于逐控制的纤维保持和固定高层状态下单步控制不可见。主命题无额外基础依赖。布尔实例隔离两项条件，并证明同一高层初态的一步隐藏效应可在第二步显现。见 [跨层耦合断点](ResearchLogs/2026-11-25-WP-08-COUPLING.md)。

### GCT-T017 可观察的合法状态转移

正式声明 `GCT.Examples.SourceState.exists_observable_transition` 位于 [Examples.SourceState](Examples/SourceState.lean)。在 `Raw = Bool × Bool`、`Action = Observation = Bool` 的模型中，合法域要求第二分量为 `true`。存在合法状态 `start`、`finish`，使 `model.act true start = finish ∧ model.observe start ≠ model.observe finish`。显式见证分别为 `(false, true)` 和 `(true, true)`。

主命题及三个反例声明的基础依赖均为 `[]`。源提交、固定版本、完整重现命令、反例和独立审查见 [WP-01 断点](ResearchLogs/2026-11-24-WP-01.md)。远端 CI 未运行于本次提交，暂无运行链接。

### GCT-T018 有限粗粒化的纤维计数

[`length_le_and_eq_iff`](GCT/Entropy/Fibers.lean) 对任意有限样本、可判定相等的两种读数及因子化粗读出，证明精细纤维长度至多为粗纤维长度。相等当且仅当粗纤维中每个样本都具有选定精细读数。重复项按出现次数计数。主命题依赖 `propext` 和 `Quot.sound`。可逆更新下纤维大小交替变化的反例、复现命令和独立审查见 [WP-05](ResearchLogs/2026-11-25-WP-05.md)。

### GCT-T019 相容路径在已实现读数上一致

对于同一源域上的观察族，[相容性复合与路径判据](GCT/Hierarchy/Projection.lean) 证明经共同中层的相容映射可复合，同端点的相容路径在每个已实现的上层读数上一致。两项定理均无额外基础依赖。菱形例子、未实现读数上的不唯一、局部逆和恢复失败见 [WP-06](ResearchLogs/2026-11-25-WP-06.md)。

### GCT-T020 显式反馈中的可观察控制

[`outputs_ne_iff_commands_ne`](GCT/Causality/Feedback.lean) 对任意显式闭环和固定旧状态证明：若新状态相等推出有效命令相等，且输出相等推出新状态相等，则下一步输出不同恰对应有效命令不同。两项条件只量化由同一旧状态及输入实现的后继。主命题无额外基础依赖。布尔模型、差异丢失及瞬时无解反例见 [WP-08](ResearchLogs/2026-11-25-WP-08.md)。

### GCT-T021 有限分支的规律继承与合流

[`law_inherited` 和 `same_continuations_iff`](GCT/Branching/History.lean) 分别验证逐步保持的谓词沿有限分支继承，以及当前完整状态相同与任意共同后缀仍同终点的等价。继承定理无额外基础依赖，合流判据依赖 `propext`。分歧后合流的实例、量词和复现见 [WP-09](ResearchLogs/2026-11-25-WP-09.md)。

### GCT-T022 读出上的生成规律

[`step_descends_iff`](GCT/Hierarchy/Dynamics.lean) 证明确定性动作在已实现读数上的唯一相容更新恰等价于两源态同读数推出行动后仍同读数。相容的单步更新可按有限动作词复合。完整响应等价在任意共同前段动作下保持。主命题依赖 `propext`、`Classical.choice` 和 `Quot.sound`。有限见证、冲突反例及复现见 [联合读出断点](ResearchLogs/2026-11-25-WP-06-DYNAMICS.md)。

### GCT-T023 投影合流与目标可见性

[`projected_continuations_iff`](GCT/Branching/Projected.lean) 验证在每个动作保持读数纤维时，同源历史当前读数一致恰等价于所有共同后缀终点同读数。任何在读数纤维上恒定的目标也在共同后缀后相同。主命题依赖 `propext`。高层状态未合流、投影再分歧和隐藏守恒量反例见 [WP-09 投影分支](ResearchLogs/2026-11-25-WP-09-PROJECTION.md)。

### GCT-T024 共享有限模型的精确联合像

[`joint_reachable_iff`](Examples/Integrated.lean) 在同一三位布尔模型中刻画 Bool 与 Nat 联合读数的可达条件。主命题无额外基础依赖。同一模型验证联合生成相容、隐藏守恒标签及延迟分歧后合流。复现及独立审查见 [集成断点](ResearchLogs/2026-11-25-WP-10-INTEGRATION.md)。

### GCT-T025 分支局部钟的拼合

[`glue_iff`](GCT/Time/BranchClock.lean) 对任意分支族、依赖位置类型及共同读数值域证明，唯一保持全部局部读数的全局钟存在，当且仅当所有同状态出现位置具有相同读数。全局域为实际出现状态。定理依赖 `Classical.choice` 和 `Quot.sound`。路径长度冲突及重标定实例见 [分支钟断点](ResearchLogs/2026-11-25-WP-04-BRANCH-CLOCK.md)。

### GCT-T026 二值条件预测的最优风险

[`refine_prediction`](GCT/Entropy/Prediction.lean) 对任意有限样本列表、二值目标和二值新增观测，证明最优错误计数非增，且等号恰在两个观测子样本共享最优常值预测时成立。基础依赖为 `propext`、`Classical.choice`、`Quot.sound`。非空样本的两侧计数用同一分母归一化。实例、复现与审稿见 [概率断点](ResearchLogs/2026-11-25-WP-05-PREDICTION.md)。

### GCT-T027 带边界通量的有限账本

[`balance_iff`](GCT/Energy/Ledger.lean) 证明当且仅当每个原始动作在每个合法状态单步平衡时，任意有限动作词的终点存量等于起点存量加沿途累积的有符号边界通量。主命题依赖 `propext`。内部转移和顺序相关的开放系统实例见 [账本断点](ResearchLogs/2026-11-25-WP-07-LEDGER.md)。

### GCT-T028 实现的统一扰动增益

[`joint_gain_iff` 和 `gain_comp`](GCT/Realization/Stability.lean) 给出自然数扰动代价下的联合增益判据及复合上界。两项主定理依赖 `propext`。自然数对的非扩张读出和平方映射无全域有限增益的反例见 [稳定性断点](ResearchLogs/2026-11-25-WP-10-STABILITY.md)。

### GCT-T029 二值条件 Shannon 熵的细分判据

[`binary_refinement`](GCT/Entropy/Shannon.lean) 对 [0,1] 内的混合权重和两项条件成功概率，比较加权细分熵和混合成功概率的熵。等号恰当一个细分事件权重为零或条件成功概率相同。主命题依赖 `propext`、`Classical.choice` 与 `Quot.sound`。纯事件、零权重与 0–1 风险不变的对照见 [Shannon 断点](ResearchLogs/2026-11-25-WP-05-SHANNON.md)。

### GCT-T030 有限多组的二值条件 Shannon 熵

[`finite_refinement`](GCT/Entropy/Shannon.lean) 以任意有限索引集及其归一化非负权重为输入，证明加权细分熵不超过合并概率的熵。等号恰在每个正权重组的条件成功概率等于合并概率时成立。主命题依赖 `propext`、`Classical.choice` 与 `Quot.sound`。三组等权严格例、第三组零权重等号例与复现见 [有限细分断点](ResearchLogs/2026-11-25-WP-05-SHANNON-FINITE.md)。

### GCT-T031 有限多类条件 Shannon 熵

[`categorical_refinement`](GCT/Entropy/Categorical.lean) 证明有限归一化条件概率向量的加权细分熵不超过合并分布的熵。等号恰当正权重组的概率向量在指定结果集上逐坐标与合并分布相同。主定理依赖 `propext`、`Quot.sound`、`Classical.choice`。权重与目标中零概率项的实例、复现和独立审稿见 [多类熵断点](ResearchLogs/2026-11-25-WP-05-SHANNON-CATEGORICAL.md)。

### GCT-T032 偏作用序列的复合域

[`run_append_some_iff`](GCT/Generator/Partial.lean) 以成功结果为目标，证明两段偏作用复合恰由同一个实际中间状态衔接。主命题依赖 `propext` 和 `Quot.sound`。全作用嵌入与布尔定义域冲突见 [偏作用断点](ResearchLogs/2026-11-25-WP-02-PARTIAL.md)。

### GCT-T033 关系式生成的有限复合

[`reaches_append_iff` 和 `reaches_iff_partial_run`](GCT/Generator/Relational.lean) 验证任意有限词的关系复合，以及确定性偏作用成功结果与其图关系可达的等价。两项定理均依赖 `propext` 和 `Quot.sound`。多后继及阻塞反例见 [关系式断点](ResearchLogs/2026-11-25-WP-02-RELATIONAL.md)。

### GCT-T034 关系式动作的投影与路径提升

[`projected_step_exact_iff`](GCT/Hierarchy/Relational.lean) 证明单步精确提升的充要条件。`reaches_projects` 无需稳定条件即可将具体路径投影，`projected_reaches_iff` 在条件成立时从指定高层起点提升任意有限投影路径。两项判据依赖 `propext`。虚假路径及多后继相容模型见 [投影关系断点](ResearchLogs/2026-11-25-WP-06-RELATIONAL.md)。

### GCT-T035 下降等级与稳定区域

[`mem_region_after_bound`](GCT/Causality/Stability.lean) 证明零等级位于目标区域、所有动作保持该区域且区域外严格下降时，从任一合法初态出发的任意有限动作词，只要长度不少于起始等级，终点就在该区域。主定理依赖 `Classical.choice`、`propext` 与 `Quot.sound`。正例与反例见 [稳定区域断点](ResearchLogs/2026-11-25-WP-08-STABILITY.md)。

### GCT-T036 指标稳定与内部状态稳定的有限对照

[InternalStability.lean](Examples/InternalStability.lean) 验证两个模式在所有有限指标读数下相同，但一者更新后固定、另一者继续交替。首次更新后的记忆探针可区分，完整粗响应无法解码这个探针值。精确观测安排、依赖与复现见 [WP-A1](ResearchLogs/2026-11-25-WP-A1.md)。

### GCT-T037 被动关联与受控通道的有限对照

[ChannelConfounding.lean](Examples/ChannelConfounding.lean) 针对给定布尔模型证明被动读数相同、成对主动读数相异，并给出共同因素未固定时的混淆反例。所有具名定理无基础依赖。精确干预及测量条件见 [WP-A2](ResearchLogs/2026-11-25-WP-A2.md)。

### GCT-T038 遮蔽条件下的联合读出与标定

[OccludedReadout.lean](Examples/OccludedReadout.lean) 给出对任意场景和已知偏置都正确的目标位解码器，以及缺少任一通道或同时允许两种未知偏置时的读数冲突。已知参考状态可以测得当时的偏置。参考偏置与目标读出偏置相同则恢复正确，偏置翻转则解码结果取反。可复现验证和观测前提见 [WP-A3](ResearchLogs/2026-11-25-WP-A3.md)。

### GCT-T039 离散采样覆盖与时序对齐

[`decode_at_iff` 和 `decode_iff_surjective`](GCT/Time/Sampling.lean) 刻画固定采样表上任意布尔信号的逐点和全信号恢复。[三时隙实例](Examples/SignalSampling.lean) 对比单次粗采样、已知对齐的完整采样和未知对齐的完整采样。在最后一种情形中，基准时隙始终可恢复，两个辅助时隙各有不同真值产生相同读数的反例。常值信号族可用一次采样恢复。复现及观测前提见 [WP-A4](ResearchLogs/2026-11-25-WP-A4.md)。

### GCT-T040 现态与保留记录上的历史恢复

[`with_record_iff`、`late_record_recovery_iff` 和 `later_recovery_implies_earlier`](GCT/Branching/Retrospective.lean) 分别给出联合恢复判据、现态补录等价和固定档案下的恢复单调性。[布尔实例](Examples/HistoryRecovery.lean) 验证提前保留信息的作用、严格的信息损失，以及后来开放档案或接入外部读数时的反例。复现及观测前提见 [WP-A5](ResearchLogs/2026-11-25-WP-A5.md)。

### GCT-T041 势函数成本界与受限可达性

[`potential_drop_bound_iff`](GCT/Energy/Ledger.lean) 沿实际状态路径累加有符号成本，给出单步和整串动作间的势函数不等式。预算约束为可达性提供必要条件。[二容器实例](Examples/TransferBudget.lean) 在指定动作及计费规则下给出充要判据，并用守恒不符、方向不符、预算不足和改变单步能力的对照检验边界。复现及观测前提见 [WP-A6](ResearchLogs/2026-11-25-WP-A6.md)。

### GCT-T042 独立高层干预与返回规律

[`clamped_readings_agree_iff`、`factors_through_high_iff` 和 `factors_through_command_iff`](GCT/Causality/Coupling.lean) 证明全取值受控读数的识别判据，以及布尔变量的配对排除判据。[布尔实例](Examples/CouplingIntervention.lean) 验证自然写入无法区分纯返回律与直通律，独立设置高层值可以区分二者，并给出交互抵消、基线覆盖不足和强制请求直达返回端的反例。复现及观测前提见 [WP-A7](ResearchLogs/2026-11-25-WP-A7.md)。

### GCT-T043 周期 Poisson 可解性与内部交换

[`solvable_iff_zero_total`、`same_source_iff_constant_shift` 和 `momentum_target_iff`](Examples/PeriodicPoisson.lean) 刻画指定三格模型的源可解性、势的常数歧义和不限幅闭合交换的精确可达范围。非负源、幅度限制与外部冲量分别给出可解性、可达性和守恒的边界。复现及观测前提见 [WP-A8](ResearchLogs/2026-11-25-WP-A8.md)。

### GCT-T044 有限分支的观测概率等价

[`event_probabilities_agree_iff`](GCT/Branching/ObservationLaw.lean) 以各读数原像的概率质量刻画所有单次观测事件的等价，允许两套模型的分支类型和读出函数不同。[三分支实例](Examples/BranchObservations.lean) 验证粗观测概率相同、经标签细化可区分，以及相同正权重支持仍可给出不同粗预测。复现及观测前提见 [WP-A9](ResearchLogs/2026-11-25-WP-A9.md)。

### GCT-T045 静态观察信息序与任意联合细化

[`refines_iff_unique_drop`、`mutual_refinement_iff_kernel_eq` 和 `refines_joint_iff`](GCT/Hierarchy/ObservationOrder.lean) 将纤维细化、实际读数的唯一因子化和联合读出联系起来。`kernel_joint_eq_iInf` 刻画联合等价关系的交。[实例](Examples/ObservationOrder.lean) 验证异类型坐标互不可比、联合严格细化、同信息的不同编码及空域边界。复现与适用范围见 [WP-06 信息序](ResearchLogs/2026-11-25-WP-06-ORDER.md)。

### GCT-T046 实际读数的连续下降

[`continuous_factorization_iff`、`realized_isQuotientMap_of_compact` 和 `realized_quotient_iff_continuity_descends`](GCT/Realization/ContinuousFactorization.lean) 验证给定子空间拓扑上的连续因子化、紧致到 Hausdorff 的充分条件，以及普遍连续下降的刻画。[布尔实例](Examples/ContinuousFactorization.lean) 给出有非平凡纤维的连续降级、移除商映射条件失败和特定常值降级仍连续的对照。复现及适用范围见 [WP-10 连续因子化](ResearchLogs/2026-11-25-WP-10-CONTINUOUS.md)。

### GCT-T047 最大共同粗化与等读数链

[`observation_refines_common`、`common_refines_iff` 和 `common_eq_iff_chain`](GCT/Hierarchy/CommonObservation.lean) 刻画各路观察都能独立确定的公共信息。公共等值关系是各路读数等价关系的上确界，等价于经单路同读数边形成的有限链。[实例](Examples/CommonObservation.lean) 显示联合可恢复与公共信息恒定可同时成立，也验证了最大公共读出恰好保留共享标签的例子及空族边界。复现见 [WP-06 公共信息](ResearchLogs/2026-11-25-WP-06-COMMON.md)。

### GCT-T048 联合与公共读出的动态相容

[`joint_preserves_fibers`、`common_preserves_fibers`、`common_successor_readings` 和 `joint_successor_readings_of_matching`](GCT/Hierarchy/ObservationDynamics.lean) 验证指定动作逐路相容时的闭包性质，以及关系式联合相容的同时匹配充分条件。[三位模型](Examples/ObservationDynamics.lean) 给出共同保持和联合匹配的正例，并证明后继的两路单项读数均可取全值时，联合可达读数仍可不同。复现及量词范围见 [WP-06 动态相容性](ResearchLogs/2026-11-25-WP-06-STABLE-READOUTS.md)。

### GCT-T049 最小动态细化与观测时域

[`response_refines_observation`、`response_preserves_fibers`、`stable_refines_response_iff` 和 `observation_stable_iff_refines_response`](GCT/Hierarchy/ResponseRefinement.lean) 刻画总确定动作下保留原读出的最小相容观察。[有限倒计时模型](Examples/ResponseRefinement.lean) 给出按计数上限变化的精确截断长度，以及不同源态具有相同完整响应的见证。复现及量词范围见 [WP-06 最小动态细化](ResearchLogs/2026-11-25-WP-06-RESPONSE-REFINEMENT.md)。

### GCT-T050 有限源态的区分长度

[`truncated_eq_response_of_settled`、`response_eq_of_agreement_through_class_bound` 和 `distinguishing_word_within_state_bound`](GCT/Hierarchy/FiniteHorizon.lean) 用截断响应等价类的增长给出充分测试长度。在 `n` 个合法状态的模型中，可区分状态的最短区分词至多长 `n-2`。[单动作链](Examples/FiniteHorizon.lean) 对每个 `n≥2` 给出达到此界的反例。复现与边界见 [WP-06 区分长度](ResearchLogs/2026-11-25-WP-06-FINITE-HORIZON.md)。

### GCT-T051 可执行有限区分器

[`find_difference_sound`、`find_difference_none_iff` 和 `find_difference_none_iff_response_eq_of_lists`](GCT/Hierarchy/FiniteDistinguisher.lean) 验证 `findDifference` 的返回值与动作、状态覆盖条件。状态列表长度足以设定搜索界，无需在程序中求商类数量。[布尔模型](Examples/FiniteDistinguisher.lean) 把可执行响应连到形式化源态模型，并验证漏动作、长度不足和成功命中的对照。复现见 [WP-06 有限区分器](ResearchLogs/2026-11-25-WP-06-FINITE-DISTINGUISHER.md)。

### GCT-T052 关系动作的最小相容细化

[`branching_readout_stable`、`stable_readout_refines_branching_iff` 和 `endpoint_response_stable_iff_refines_branching`](GCT/Hierarchy/RelationalRefinement.lean) 构造最小相容细化，刻画有限终点响应何时等价于它。[七状态反例](Examples/RelationalRefinement.lean) 具有相同终点响应却无法逐步匹配。共享标签正例显示最小细化可合并完整状态。复现及范围见 [WP-06 关系式细化](ResearchLogs/2026-11-25-WP-06-RELATIONAL-REFINEMENT.md)。

### GCT-T053 有限分支细化的收敛轮数

[`successor_partition_iff_classes`、`settled_round_eq_branching_kernel` 和 `relational_round_eq_branching_at_class_bound`](GCT/Hierarchy/RelationalRounds.lean) 证明有限后继迭代的逐轮细化、稳定值和 `n-c` 上界。计数论证与确定模型共用。[死锁及倒计时链](Examples/RelationalRounds.lean) 验证第 `k` 轮的分类和上界可达到。复现及范围见 [WP-06 分支细化轮数](ResearchLogs/2026-11-25-WP-06-RELATIONAL-ROUNDS.md)。

### GCT-T054 可执行的有限关系判定器

[`check_relational_round_correct` 和 `check_branching_equivalence_correct`](GCT/Hierarchy/RelationalDecision.lean) 分别把布尔检查连接到指定深度的后继匹配和最小相容细化。状态表长度为 `m` 时，默认检查 `m-1` 轮，状态表允许重复，动作表也只要求覆盖。[有限关系实例](Examples/RelationalDecision.lean) 同时验证死锁可区分、不同完整源态仍可合并，以及覆盖或深度不足时的误判。复现及范围见 [WP-06 有限关系判定器](ResearchLogs/2026-11-25-WP-06-RELATIONAL-DECISION.md)。

### GCT-T055 有限后继下的全深度匹配

[`all_relational_rounds_iff_branching_of_finite_successors`](GCT/Hierarchy/RelationalLimit.lean) 将所有有限轮次的交连接到最小相容细化。有限性只用于固定动作下的候选后继，反向蕴含对任意关系成立。[有限分支的无限状态模型](Examples/FiniteBranching.lean) 见证不同源态可以合并，且单个模型内仍可能没有统一的充分深度。[无限分支反例](Examples/InfiniteBranching.lean) 中两个根通过所有有限深度，整体仍可区分。[复现与审查](ResearchLogs/2026-11-25-WP-06-RELATIONAL-LIMIT.md)

### GCT-T056 二值成对事件的概率判据

[`paired_event_probabilities_agree_iff`](GCT/Branching/PairedObservationLaw.lean) 以两个坐标为真的概率和两个读数相等的概率刻画全部成对事件的等价。[公平位对照](Examples/PairedBranchObservations.lean) 比较重复同一位与独立抽样，验证边际相同但联合事件概率可不同。[复现与适用前提](ResearchLogs/2026-11-25-WP-A9-PAIRED.md)

### GCT-T057 概率投影相容与观测轨迹

[`same_next_reading_probabilities_iff_trace_probabilities`](GCT/Branching/ProbabilisticProjection.lean) 刻画同读数状态的有限观测轨迹同分布，并证明轨迹概率位于 `[0,1]`。[四态模型](Examples/ProbabilisticProjection.lean) 给出同读数而完整后继分布不同的正例，以及后继读数支持相同但轨迹概率不同的反例。[复现与审查](ResearchLogs/2026-11-25-WP-09-PROBABILISTIC-PROJECTION.md)

### GCT-T058 概率转移的最粗相容细化

[`probability_round_coarsest_stable`](GCT/Branching/ProbabilityRefinement.lean) 用类概率加总证明逐轮细化，复用有限分区计数得到上界。稳定分区保留原读出，并且保留原读出的任何相容细化都细化该分区。[正反例](Examples/ProbabilityRefinement.lean) 核对已相容的初始读数及有限轨迹同分布的两个根在第二轮被区分的情形。[复现与审查](ResearchLogs/2026-11-25-WP-09-PROBABILITY-REFINEMENT.md)

### GCT-T059 可执行的精确概率细化判定器

[`check_probability_round_correct` 与 `check_probability_equivalence_correct`](GCT/Branching/ProbabilityDecision.lean) 将有理数计算分别连到对应实数模型的指定轮次和最粗相容分区。[运行对照](Examples/ProbabilityDecision.lean) 验证公平模型的合并及七状态模型的第二轮区分。[复现与适用范围](ResearchLogs/2026-11-25-WP-09-PROBABILITY-DECISION.md)

### GCT-T060 公开历史反馈的同分布判据

[`public_feedback_trace_probability_eq_weight_mul` 与 `same_next_reading_probabilities_iff_public_feedback_traces`](GCT/Causality/ProbabilisticFeedback.lean) 把公开控制器下的联合轨迹概率分解为固定动作轨迹概率与沿途动作选择权重，并给出对所有公开控制器的同分布判据。[布尔正反例](Examples/ProbabilisticFeedback.lean) 比较公开读数适应与隐藏状态控制。[复现与审查](ResearchLogs/2026-11-25-WP-08-PROBABILISTIC-FEEDBACK.md)

### GCT-T061 有限动作序列的期望守恒

[`expected_after_preserves_iff` 与 `expected_after_preserves_of_positive_support`](GCT/Energy/ExpectedInvariant.lean) 分别给出一步期望判据及逐条正概率转移的充分条件。[三状态正反例](Examples/ExpectedInvariant.lean) 核对公平分支各自改变量但期望守恒，以及相同支持的偏置转移可改变期望。[复现与范围](ResearchLogs/2026-11-25-WP-07-EXPECTED-INVARIANT.md)

### GCT-T062 二阶矩与逐分支守恒

[`second_moment_preserved_iff_positive_support` 与 `expected_moments_preserve_iff_positive_support`](GCT/Energy/SecondMomentInvariant.lean) 由期望平方差刻画一步及固定有限动作序列的守恒。[随机交换正例](Examples/SecondMomentInvariant.lean) 中不同后继仍保持同一量。[三状态反例](Examples/ExpectedInvariant.lean) 分别保留均值或二阶矩，并使正概率分支改变量。[复现与审查](ResearchLogs/2026-11-25-WP-07-SECOND-MOMENT-INVARIANT.md)

### GCT-T063 状态依赖随机策略下的期望守恒

[`mixed_transition_expectation` 与 `expected_after_stage_rules_preserves_iff`](GCT/Energy/AdaptiveExpectedInvariant.lean) 把每阶段的随机动作转为混合转移，刻画任意起点与有限阶段规则序列的期望守恒。[三状态正反例](Examples/AdaptiveExpectedInvariant.lean) 对照逐动作守恒与等权混合掩盖单动作偏移。[复现与范围](ResearchLogs/2026-11-25-WP-07-ADAPTIVE-EXPECTED-INVARIANT.md)

### GCT-T064 有界停止时的期望守恒

[`expected_at_bounded_stop_preserves_iff`](GCT/Time/BoundedStopping.lean) 用剩余步数归纳和单步点质量策略，将逐动作的一步判据等价地推广到有界历史停止。[三状态正反例](Examples/BoundedStopping.lean) 允许分支在不同步数结束，并对照用未来结果回选读数时的期望偏移。[复现与前提](ResearchLogs/2026-11-25-WP-04-BOUNDED-STOPPING.md)

### GCT-T065 有界停止时的期望通量平衡

[`expected_bounded_stop_balance_iff` 与 `expected_bounded_stop_balance_of_positive_support`](GCT/Energy/BoundedFlux.lean) 刻画全部有界历史停止规则下的期望平衡，并给出逐条正概率转移平衡的充分条件。[三状态例](Examples/BoundedFlux.lean) 核对非零累计期望通量、偏置模型下零通量失衡，以及公平模型中期望平衡与逐分支失衡并存。[复现与范围](ResearchLogs/2026-11-25-WP-07-BOUNDED-FLUX.md)

### GCT-T066 有界停止时的账目残差平方

[`expected_squared_residual_at_bounded_stop_eq` 与 `expected_squared_residual_at_bounded_stop_zero_iff`](GCT/Energy/BoundedResidual.lean) 给出累计残差的平方恒等式和逐条平衡判据。[有限模型](Examples/BoundedResidual.lean) 核对非零平方期望、有符号通量逐分支平衡，以及去掉零均值后两种方向的偏离。[复现与范围](ResearchLogs/2026-11-25-WP-07-BOUNDED-RESIDUAL.md)

### GCT-T067 有界停止时的读数与累计通量联合投影

[`same_next_readout_flux_iff_stopped_probabilities` 与 `expected_at_observed_flux_stop_eq_of_same_next`](GCT/Branching/StoppedFluxProjection.lean) 给出逐动作的一步联合分布判据，也保持终点联合结果的任意实值函数的期望。[四状态正反例](Examples/StoppedFluxProjection.lean) 对照公开通量和依赖隐藏态的通量。[复现与范围](ResearchLogs/2026-11-25-WP-09-STOPPED-FLUX-PROJECTION.md)

### GCT-T068 最粗联合通量相容细化

[`flux_probability_round_coarsest_stable` 与 `flux_probability_round_eq_coarsest_of_enough`](GCT/Branching/FluxProbabilityRefinement.lean) 证明最粗性和稳定轮数界。`flux_probability_stable_iff_stopped_probabilities` 将相容性连接到 T067 的商类读数与累计通量联合分布。[三状态倒数模型](Examples/FluxProbabilityRefinement.lean) 达到两轮上界。[复现与范围](ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-REFINEMENT.md)

### GCT-T069 精确有理数联合通量判定器

[`check_flux_probability_round_correct` 与 `check_flux_probability_equivalence_correct`](GCT/Branching/FluxProbabilityDecision.lean) 给出逐轮和默认深度的正确性。在[运行见证](Examples/FluxProbabilityDecision.lean)中，三状态模型到第二轮才分开，四状态模型的联合概率仅差 `10⁻²⁰` 时第一轮即分开。[复现与范围](ResearchLogs/2026-11-25-WP-09-FLUX-PROBABILITY-DECISION.md)

### GCT-T070 精确商转移与公开停止重放

`flux_probability_stable_iff_exists_unique_quotient_flux_kernel` 给出精确商转移的存在性和唯一性判据。`expected_at_quotient_flux_stop_eq` 证明共同有界公开规则下，从对应原状态和商类出发的任意终点读数与累计通量函数期望相同。四状态模型验证同一后继类有两种正概率通量，以及重放可失败的边界。[定理](GCT/Branching/QuotientFlux.lean) · [四状态见证](Examples/QuotientFlux.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX.md)

### GCT-T071 两级商转移的复合

`coarsened_fine_flux_row_on_representative` 给出每行联合汇总的一致性。`flux_probability_stable_iff_coarsened_fine_rows_agree` 刻画第二级转移何时只依赖粗类。两层相容时，`iterated_quotient_flux_kernel_eq_direct` 和 `expected_at_iterated_quotient_flux_stop_eq` 分别验证联合核及共同粗层公开规则下的终点函数期望。[定理](GCT/Branching/QuotientFluxComposition.lean) · [见证](Examples/QuotientFluxComposition.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX-COMPOSITION.md)

### GCT-T072 同时粗化状态与通量标签

`joint_flux_projection_compatible_iff_exists_unique` 给出精确粗核的判据。`expected_at_joint_flux_projection_eq_of_add_on_support` 检查从指定初始集合出发的正概率累计更新，并保持共同粗层规则下的终点函数期望。平方映射的每步转移概率精确，先累计后映射得 `4`，逐步映射后累计得 `2`。[定理](GCT/Branching/JointFluxProjection.lean) · [见证](Examples/JointFluxProjection.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-09-JOINT-FLUX-PROJECTION.md)

### GCT-T073 粗边记录中的残差恢复

`ledger_residual_decode_iff` 刻画已实现记录上的唯一解码。`ledger_residual_eq_coarse_iff_hidden_balance` 给出直接用粗账公式计算残差的准确条件。`expected_squared_ledger_residual_eq_recovered` 将正概率边上的精确解码用于原过程的有界停止平方期望。[定理](GCT/Energy/LedgerRecovery.lean) · [见证](Examples/LedgerRecovery.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-07-LEDGER-RECOVERY.md)

### GCT-T074 在精确粗核上累计解码残差

`expected_at_decoded_ledger_stop_eq` 和 `expected_at_quotient_decoded_ledger_stop_eq` 证明精确粗核与残差解码保持终点函数期望。通量标签继续供策略和停止规则读取，只有解码出的实值残差进入累计量。[定理](GCT/Energy/StoppedLedgerReplay.lean) · [见证](Examples/StoppedLedgerReplay.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-REPLAY.md)

### GCT-T075 带随机残差的精确商核

`joint_ledger_reward_stable_iff_exists_unique_kernel` 给出精确商核的充要条件。`quotient_ledger_reward_public_probability` 验证忘掉残差后仍得到原公开转移。`expected_at_quotient_hidden_ledger_stop_eq` 保持终点读数与累计残差的任意实值函数的期望。[定理](GCT/Energy/HiddenLedgerReplay.lean) · [正例](Examples/HiddenRewardReplay.lean) · [反例](Examples/HiddenRewardIncompatibility.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-07-HIDDEN-LEDGER-REPLAY.md)

### GCT-T076 公开转移格的矩匹配与停止重放

`reward_moments_eq_iff_quadratic_tests` 给出零至二阶加权矩和单步二次测试的等价。`expected_at_joint_hidden_reward_stop_eq_of_moments` 证明有界停止重放。`expected_at_quotient_ledger_stop_eq_of_moments` 以商类代表的转移行为粗核。低阶矩匹配仍允许四阶矩不同。[单步判据](GCT/Branching/RewardMoments.lean) · [停止重放](GCT/Branching/StoppedRewardMoments.lean) · [代表元粗核](GCT/Energy/StoppedLedgerMoments.lean) · [正例](Examples/StoppedRewardMomentReplay.lean) · [反例](Examples/StoppedRewardMomentBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-07-STOPPED-LEDGER-MOMENTS.md)

### GCT-T077 二值概率回传的分布识别

`binary_return_injective_iff` 给出固定通道的单射判据。`binary_return_decode_true_mass` 和 `binary_return_distance` 分别给出逆公式与概率差的缩放比例。相同行和随干预变化的通道有独立反例。[定理](GCT/Causality/BinaryReturn.lean) · [带噪正例](Examples/BinaryReturn.lean) · [反例](Examples/BinaryReturnBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-RETURN.md)

### GCT-T078 有限概率回传的分布识别

`finite_return_eq_iff_effect_zero` 刻画两组高层分布何时有相同的低层返回。`finite_return_injective_iff` 给出固定通道的单射判据，逆向构造用到了非零零和扰动的正负部分归一化。[定理](GCT/Causality/FiniteReturn.lean) · [归一化](GCT/Entropy/SignedDifference.lean) · [正例](Examples/FiniteReturn.lean) · [反例](Examples/FiniteReturnBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-FINITE-RETURN.md)

### GCT-T079 固定回传下的高层期望识别

`finite_return_expectation_eq_iff` 刻画同一低层分布下目标期望相等的条件。`finite_return_expectation_decode_iff` 将其表述为实际低层分布上的唯一解码。同一个三状态通道能恢复第三个状态的概率，且会合并前两个状态。[定理](GCT/Causality/ReturnExpectation.lean) · [正例](Examples/ReturnExpectation.lean) · [反例](Examples/ReturnExpectationBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-RETURN-EXPECTATION.md)

### GCT-T080 可识别期望的低层评分表示

`finite_return_expectation_eq_iff_score` 把期望可识别性等价为实值评分的逐行表示。`finite_return_expectation_decode_iff_score` 将评分存在与实际低层分布上的唯一解码等价。`expectation_return_score` 给出混合后直接用评分计算高层期望的等式。[定理](GCT/Causality/ReturnScore.lean) · [线性分解](GCT/Realization/LinearFactorization.lean) · [有界评分正例](Examples/ReturnScore.lean) · [同通道反例](Examples/ReturnScoreBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-RETURN-SCORE.md)

### GCT-T081 有限因果关系的全局钟

`exists_strict_causal_clock_iff` 给出无环性判据。`causal_predecessor_clock_strict` 与 `causal_predecessor_clock_lt_card` 验证严格前驱数钟及其上界。[定理](GCT/Time/CausalClock.lean) · [菱形见证](Examples/CausalClock.lean) · [边界见证](Examples/CausalClockBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-04-CAUSAL-CLOCK.md)

### GCT-T082 单根可达模型的逐边加一钟

`unit_causal_clock_reaches_length` 给出沿路径的钟值差。`exists_unique_rooted_unit_causal_clock_iff` 以根路径长度一致性刻画唯一的根归零钟。[定理](GCT/Time/UnitCausalClock.lean) · [正例](Examples/UnitCausalClock.lean) · [边界见证](Examples/UnitCausalClockBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-04-UNIT-CAUSAL-CLOCK.md)

### GCT-T083 逐点最小的严格自然数钟

`exists_strict_causal_clock_iff_incoming_paths_bounded` 刻画严格钟何时存在。`longest_path_clock_attained` 保证最长长度由实际路径达到，`longest_path_clock_strict` 与 `longest_path_clock_le` 验证严格性和逐点最小性。[定理](GCT/Time/LongestPathClock.lean) · [正例](Examples/LongestPathClock.lean) · [反例](Examples/LongestPathClockBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-04-LONGEST-PATH-CLOCK.md)

### GCT-T084 正概率读数后的高层后验期望

`return_posterior_expectation_eq_iff_score` 等价于似然加权目标的实值评分存在。`expectation_return_posterior_eq_score_div` 由完整低层分布计算该后验期望。[后验构造](GCT/Causality/ReturnConditioning.lean) · [定理](GCT/Causality/ReturnPosterior.lean) · [正例](Examples/ReturnPosterior.lean) · [反例](Examples/ReturnPosteriorBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-RETURN-POSTERIOR.md)

### GCT-T085 同状态下成对二值回传的分布识别

`paired_binary_return_first_true` 与 `paired_binary_return_both_true` 提取条件真值概率的一阶矩和二阶矩。`paired_binary_return_injective_iff` 给出三状态先验识别的充要条件。[矩公式](GCT/Causality/BinaryPairReturn.lean) · [定理](GCT/Causality/RepeatedBinaryReturn.lean) · [正例](Examples/RepeatedBinaryReturn.lean) · [反例](Examples/RepeatedBinaryReturnBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-REPEATED-BINARY-RETURN.md)

### GCT-T086 有限次二值回传的矩等价

`binary_word_return_eq_iff_moments` 用前 `k` 位全真的边缘事件提取第 `k` 阶矩，并用每个完整读数序列的多项式展开重建分布。零次读取只保留归一化。[乘积通道与前缀公式](GCT/Causality/BinaryWordLaw.lean) · [定理](GCT/Causality/BinaryWordReturn.lean) · [正例](Examples/BinaryWordReturn.lean) · [反例](Examples/BinaryWordReturnBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-WORD-RETURN.md)

### GCT-T087 识别整个先验所需的最少读取次数

`binary_word_return_injective_iff` 把矩等价与插值、线性维数以及重合偏置的点先验合在一起。四状态正例的最少读取次数为三次。重合偏置反例对任意有限读取次数成立。[定理](GCT/Causality/BinaryWordIdentification.lean) · [正例](Examples/BinaryWordIdentification.lean) · [反例](Examples/BinaryWordIdentificationBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-WORD-IDENTIFICATION.md)

### GCT-T088 重合偏置的类质量识别

`binary_word_return_eq_bias_class_return` 证明高层混合读数经偏置类分布分解。`binary_word_return_identifies_bias_prior_iff` 利用任意类分布均可提升到高层先验，给出类数对应的精确读取阈值。[偏置类](GCT/Causality/BinaryBiasClasses.lean) · [定理](GCT/Causality/BinaryBiasIdentification.lean) · [正例](Examples/BinaryBiasIdentification.lean) · [反例](Examples/BinaryBiasIdentificationBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-IDENTIFICATION.md)

### GCT-T089 不同通道的加权偏置分布比较

`binary_word_return_eq_iff_common_bias_prior` 把两个通道的偏置嵌入同一个有限集合，比较其先验推送分布。`binary_word_return_eq_of_same_common_bias_prior` 将偏置分布相等推广到任意长度的观测等价。[共同偏置域](GCT/Causality/CommonBinaryBias.lean) · [定理](GCT/Causality/BinaryBiasComparison.lean) · [正例](Examples/BinaryBiasComparison.lean) · [反例](Examples/BinaryBiasComparisonBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-COMPARISON.md)

### GCT-T090 跨通道比较的统一最少读取次数

`uniform_binary_bias_identification_iff` 用并集基数证明充分性，并用每侧有 `d` 个偏置的交错二项式构造证明必要性。`binary_word_return_eq_iff_cross_moments` 将跨通道完整分布的相等转成矩相等。[跨通道矩](GCT/Causality/CrossBinaryMoments.lean) · [交错模型](GCT/Causality/InterleavedBinaryMixtures.lean) · [阈值](GCT/Causality/UniformBinaryIdentification.lean) · [实例](Examples/UniformBinaryIdentification.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-UNIFORM-BINARY-IDENTIFICATION.md)

### GCT-T091 已知偏置上的矩反演稳定性

`binary_prior_mass_sub_eq_sum_moment_differences` 把一个质量差写成对应矩差的精确线性组合。`abs_binary_bias_prior_mass_sub_le_moment_error` 给出各偏置类的误差界，包括通道行有重合偏置时的总质量。[重建](GCT/Causality/BinaryMomentReconstruction.lean) · [稳定性](GCT/Causality/BinaryMomentStability.lean) · [正例](Examples/BinaryMomentStability.lean) · [反例](Examples/BinaryMomentStabilityBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-MOMENT-STABILITY.md)

### GCT-T092 由总变差控制读数矩和偏置类质量

`abs_binary_word_moment_sub_le_total_variation` 将完整读数分布的总变差用于全真前缀事件。`abs_binary_bias_prior_mass_sub_le_word_total_variation` 把该界代入类质量的矩反演界。[总变差](GCT/Entropy/TotalVariation.lean) · [读数矩](GCT/Causality/BinaryWordTotalVariation.lean) · [稳定性](GCT/Causality/BinaryWordStability.lean) · [正例](Examples/BinaryWordStability.lean) · [反例](Examples/BinaryWordStabilityBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-WORD-STABILITY.md)

### GCT-T093 由偏置间隔控制类质量误差放大

`bias_selector_coefficient_sum_le_gap` 用系数递推和分母间隔下界估计拉格朗日多项式的绝对系数和。`abs_binary_bias_prior_mass_sub_le_word_total_variation_of_gap` 将该因子代入类质量稳定性定理。[系数递推](GCT/Causality/BiasProductCoefficientBound.lean) · [间隔界](GCT/Causality/BiasSeparation.lean) · [稳定性](GCT/Causality/BinaryBiasGapStability.lean) · [正例](Examples/BinaryBiasGapStability.lean) · [下界](Examples/BinaryBiasGapStabilityBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-STABILITY.md)

### GCT-T094 最少读取时的间隔放大指数下界

`binary_word_total_variation_eq_top_moment_of_lower_eq` 将匹配低阶矩时的总变差精确化为最高阶矩差。`no_smaller_inverse_bias_gap_power` 用等距校准和交错二项式权重否定更低非负整数指数的统一界。[最高阶矩](GCT/Causality/BinaryWordMomentTotalVariation.lean) · [下界](GCT/Causality/BinaryBiasGapSharpness.lean) · [三偏置对照](Examples/BinaryBiasGapSharpness.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-SHARPNESS.md)

### GCT-T095 偏置校准误差向完整读数分布传播

`binary_word_calibration_total_variation_le_expectation` 给出逐状态误差界的先验加权平均。`binary_word_calibration_total_variation_le_of_bias_error` 给出统一校准误差下的精确上界。[有限分布重叠](GCT/Entropy/TotalVariationOverlap.lean) · [条件读数](GCT/Causality/BinaryWordCalibrationRow.lean) · [混合读数](GCT/Causality/BinaryWordCalibration.lean) · [取等实例](Examples/BinaryWordCalibration.lean) · [先验变化反例](Examples/BinaryWordCalibrationBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-WORD-CALIBRATION.md)

### GCT-T096 通道校准误差下的参考类质量恢复

`abs_reference_binary_bias_prior_mass_sub_le_fit_add_calibration` 先把拟合先验代回参考通道，再用总变差三角不等式合并两种误差。`abs_reference_binary_bias_prior_mass_sub_le_fit_add_bias_error_of_gap` 用统一校准误差和参考偏置间隔给出显式界。[总变差三角不等式](GCT/Entropy/TotalVariationTriangle.lean) · [定理](GCT/Causality/BinaryWordMisfitStability.lean) · [取等实例](Examples/BinaryWordMisfitStability.lean) · [反例](Examples/BinaryWordMisfitStabilityBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-WORD-MISFIT-STABILITY.md)

### GCT-T097 前缀频率的无偏性与方差

`expectation_binary_prefix_frequency_eq_moment` 把经验频率均值识别为偏置矩。`expectation_binary_prefix_frequency_centered_square_eq` 给出精确方差。[独立样本](GCT/Entropy/IndependentSamples.lean) · [样本均值](GCT/Entropy/SampleMean.lean) · [前缀频率](GCT/Causality/BinaryPrefixMomentSampling.lean) · [数值实例](Examples/BinaryPrefixMomentSampling.lean) · [依赖采样反例](Examples/BinaryPrefixMomentSamplingBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-SAMPLING.md)

### GCT-T098 多个前缀矩的同时误差保证

`predicate_probability_binary_prefix_moment_error_le` 给出单阶失败概率上界。`predicate_probability_all_binary_prefix_moments_within_ge` 用有限并集界得到同一批样本上的同时保证。[有限事件](GCT/Entropy/PredicateProbability.lean) · [Chebyshev 不等式](GCT/Entropy/FiniteChebyshev.lean) · [定理](GCT/Causality/BinaryPrefixMomentConfidence.lean) · [数值实例](Examples/BinaryPrefixMomentConfidence.lean) · [依赖采样反例](Examples/BinaryPrefixMomentConfidenceBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-PREFIX-MOMENT-CONFIDENCE.md)

### GCT-T099 有限样本下的偏置类质量估计

`abs_empirical_binary_bias_mass_sub_le_of_prefix_moments` 将同批样本的矩误差传到全部类，`predicate_probability_all_binary_bias_masses_within_ge` 继承同时概率界。`sum_empirical_binary_bias_mass` 核对总和为一。在两偏置例中，64 条独立序列给出至少 `3/4` 的概率使两类误差均不超过 `1/4`。全真样本有正概率且给出 `−1/2,3/2`。[定理](GCT/Causality/BinaryBiasMassEstimation.lean) · [实例与反例](Examples/BinaryBiasMassEstimation.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-MASS-ESTIMATION.md)

### GCT-T100 合法分布修正的误差与偏差

`sum_abs_clip_normalize_sub_le_div` 给出可取等的总绝对误差缩放。`predicate_probability_binary_bias_repaired_total_variation_ge` 将 T099 的同时误差事件用于已修正的概率分布。单次读数模型中的高偏置类真实质量与原估计均值同为 `1/4`，修正均值升至 `3/8`。[修正引理](GCT/Entropy/ClipNormalize.lean) · [总变差定理](GCT/Causality/BinaryBiasMassRepair.lean) · [取等与去前提对照](Examples/ClipNormalize.lean) · [抽样实例](Examples/BinaryBiasMassRepair.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-MASS-REPAIR.md)

### GCT-T101 重参数化的联合读出与方向

`covers_readout_iff_range_eq` 和 `covers_readout_iff_pointwise_laws` 把每个联合读数具有新代表分别等价为值域相等及按同一读数表达的所有逐点规律保持。`covers_readout_comp_iff` 给出分阶段判据。`preserves_earlier_iff_causal_laws` 给出先后对上的规律从旧域传到新域的精确条件。[定理](GCT/Time/Reparametrization.lean) · [联合覆盖实例](Examples/Reparametrization.lean) · [方向正反例](Examples/ReparametrizationOrder.lean) · [复现与历史对照](ResearchLogs/2026-11-25-WP-04-REPARAMETRIZATION.md)

### GCT-T102 有限观测的重复判别

`event_midpoint_error_bounds` 给出分模型的误判界，`exists_midpoint_errors_le` 证明有限观测律不同即有一个选定事件和足够样本，使两类误判同时满足任意正容差。`randomized_errors_sum_one_of_equal_observed_laws` 给出观测同分布时的失败判据。[定理](GCT/Branching/ObservationDiscrimination.lean) · [可区分性](GCT/Branching/ObservationDistinguishability.lean) · [成对实例](Examples/ObservationDiscrimination.lean) · [依赖反例](Examples/ObservationDiscriminationBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-A9-OBSERVATION-DISCRIMINATION.md)

### GCT-T103 固定样本的最优平均误判率

`average_decision_error_ge_total_variation` 给出等权平均误判率的精确下界，`average_decision_error_eq_optimal_iff` 刻画所有达到下界的随机规则。`optimal_likelihood_decision_error_eq` 给出确定规则见证。独立成对读数对照的最优平均误判率为 `2^{−(N+1)}`，三值单次观测的反例中指定事件的中点规则误判率为 `1/4`，完整似然规则为 `1/8`。[定理](GCT/Branching/ObservationBayesRisk.lean) · [任意样本量实例](Examples/ObservationBayesRisk.lean) · [边界](Examples/ObservationBayesRiskBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-A9-OBSERVATION-BAYES-RISK.md)

### GCT-T104 读出粗化何时保持最优判别

`average_decision_error_pushforward` 保证细域计算的粗读出规则和粗域中同一规则的风险一致。`optimal_likelihood_decision_error_pushforward_eq_iff_no_opposite_likelihood` 给出精确等号条件，`optimal_likelihood_decision_error_pushforward_sub_eq_fiber_excess` 算出增加量。[等号条件](GCT/Branching/ObservationBayesRiskCoarsening.lean) · [损失公式](GCT/Branching/ObservationBayesRiskLoss.lean) · [三值正反例](Examples/ObservationBayesRiskCoarsening.lean) · [成对模型](Examples/PairedObservationBayesRiskCoarsening.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-A9-OBSERVATION-COARSENING.md)

### GCT-T105 共享随机读出何时保持最优判别

`total_variation_mixture_eq_iff_no_opposite_likelihood` 和 `optimal_likelihood_decision_error_mixture_eq_iff_no_opposite_likelihood` 分别给出总变差与最优风险的等号条件。`optimal_likelihood_decision_error_mixture_sub_eq_channel_excess` 给出精确风险增加量。成对读数保留相等标志并添加公平噪声，风险仍为 `1/4`。共同的二值翻转通道把相反点分布的风险从零升到翻转概率。删去共用通道的前提后，相同输入律的风险可从 `1/2` 降到零。[定理](GCT/Branching/ObservationBayesRiskChannel.lean) · [联合律](GCT/Branching/JointObservationLaw.lean) · [成对模型](Examples/PairedObservationBayesRiskChannel.lean) · [反例](Examples/ObservationBayesRiskChannelBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-A9-OBSERVATION-CHANNEL.md)

### GCT-T106 共享随机读出的最紧统一收缩界

`total_variation_mixture_le_contraction` 给出任意两个输入律的总变差上界，`channel_contraction_coefficient_isLeast` 证明最小性，`channel_contraction_coefficient_lt_one_iff` 刻画严格收缩。对称二值翻转的系数为 `1−2ε`，由相反点输入达到。三个通道行的重叠图即使连通，系数仍可为一。[定理](GCT/Branching/ObservationChannelContraction.lean) · [取等实例](Examples/ObservationChannelContraction.lean) · [重叠边界](Examples/ObservationChannelContractionBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-A9-OBSERVATION-CONTRACTION.md)

### GCT-T107 固定有限通道的稳定恢复

`finite_return_total_variation_le_of_left_inverse` 用左逆的逐列绝对值和给出可核验的逆向误差界。`finite_return_total_variation_positive_lower_bound_iff` 将统一正下界与单射等价。`exists_finite_return_total_variation_one_of_effect_zero` 把任意不可见的非零零和扰动化为两组总变差为一且输出完全相同的合法先验。[定理](GCT/Causality/FiniteReturnStability.lean) · [严格收缩与稳定恢复](Examples/FiniteReturnStability.lean) · [失败见证](Examples/FiniteReturnStabilityBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-08-FINITE-RETURN-STABILITY.md)

### GCT-T109 快照分叉后的原线独立性

`original_run_noninterference_iff` 在相同原线输入史的比较中，将单步独立性与任意有限时域上的原线结果一致等价。`original_prefix_states_agree` 给出每个前缀的一致性。`original_step_independent_iff_update` 刻画实际原线读数上只依赖原线输入的更新。模型验证从已保存快照启动分支并改变其输入的正例，以及分支先写入状态、到第二步才影响原线的反例。[定理](GCT/Branching/ForkIndependence.lean) · [正例](Examples/SnapshotBranching.lean) · [反馈反例](Examples/SnapshotBranchingBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-S1-SNAPSHOT-FORK.md)

### GCT-T110 带日期快照的合法性与后续响应

`dated_snapshot_attainable_iff_of_anchor` 在指定尺度能确定日期和其他读数时，给出检验快照合法性的精确条件。`unique_response_iff_attainable_and_agreement_through_bound` 将后续唯一性归约为快照可达和有限长度的响应比较。示例中 1750 年档案和依规则生成的 3100 年候选都能用于合法初始化，两个相继的创建事件可以选择递减的分支内日期。[定理](GCT/Branching/SnapshotInitialization.lean) · [日期实例](Examples/DatedSnapshotFork.lean) · [联合可达与粗快照反例](Examples/DatedSnapshotBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-S2-DATED-SNAPSHOT.md)

### GCT-T111 随机分叉的原线轨迹和联合观测

`same_next_reading_probabilities_iff_projected_trace_probabilities` 允许改变完整指令中被投影掉的分支部分，并给出保持全部有限原线轨迹概率的精确单步判据。共享公平随机位与独立位的原线轨迹同分布，同一试次两线读数相等的概率分别为 `1` 与 `1/2`。延迟回传模型中，第一步原线边缘相同，两步都为真的概率分别为 `1/4` 与 `1/2`。[定理](GCT/Branching/ProbabilisticProjection.lean) · [正例](Examples/ProbabilisticForkObservation.lean) · [反例](Examples/ProbabilisticForkBoundary.lean) · [复现与范围](ResearchLogs/2026-11-25-WP-S3-PROBABILISTIC-FORK.md)

### GCT-T112 独立高层设值与低层反馈轨迹

`controlled_feedback_traces_agree_iff_return_ignores_high` 将全部有限低层轨迹的干预不变性归约为返回律与实际高层设值无关。布尔反馈模型自然运行时的联合轨迹律等于直通机制。仅第一步设为高层真值，两步低层均为真的概率在两模型中分别为 `9/16` 与 `3/16`。读取设值请求的旁路可以复现中介模型的全部联合转移。[定理](GCT/Causality/HierarchicalFeedback.lean) · [正反例](Examples/HierarchicalFeedback.lean) · [复现与证据](ResearchLogs/2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md)

### GCT-T113 共同读数上的有限分布相容

`exists_observation_coupling_iff_reading_probabilities_agree` 给出两个边缘律具有匹配共同读数的联合分布的充要条件。充分方向在每个正质量纤维内按边缘乘积除以共同质量构造，零质量纤维的边缘原子均为零。共同读出类型有限时可直接比较 `pushforwardDistribution`。共享公平位的两个合法联合律能使私有位相等的概率为 `1` 或 `1/2`。两个布尔边缘均具有全支持时，共同读数的真值概率 `1/4` 和 `3/4` 仍排除合法联合分布。[定理](GCT/Branching/ObservationCoupling.lean) · [正反例](Examples/ObservationCoupling.lean) · [隔离复验](ResearchLogs/2026-11-25-WP-U1-OBSERVATION-COUPLING.md)

### GCT-T114 受控共同转移与边缘轨迹

`exists_controlled_observation_coupling_iff` 把 T113 逐行应用到合法共同状态。`trace_probability_eq_of_transition_projection` 处理有限状态间的精确转移投影，适用于目标状态上任意指定的读出。实例从共同初态取得概率 `1/16` 的两步路径。更换右侧转移后，同一指令给出不同的共同读数概率，阻止共同转移。另有三个公平成对律在所有单坐标重叠相容，却没有共同三元律。[定理](GCT/Branching/ControlledObservationCoupling.lean) · [受控正反例](Examples/ControlledObservationCoupling.lean) · [三层反例](Examples/TripleObservationCoupling.lean) · [隔离复验](ResearchLogs/2026-11-25-WP-U2-CONTROLLED-COUPLING.md)

### GCT-T115 确定运行的点质量轨迹概率

`deterministic_trace_map_fst` 验证记录的指令投影。`trace_probability_deterministic_transition` 证明概率轨迹与同一指令词的逐步确定记录精确一致，匹配概率为 `1`，不匹配为 `0`。两条记录的指令和末项相同而前缀读数不同，仍能分辨。公平随机位的一步和指定两步记录分别有概率 `1/2` 和 `1/4`。[定理](GCT/Branching/DeterministicTrace.lean) · [正反例](Examples/DeterministicTrace.lean) · [隔离复验](ResearchLogs/2026-11-25-WP-I1-DETERMINISTIC-TRACE.md)

### GCT-T116 同一合法域上的确定与随机生成

`exists_shared_state_iff` 给出共享记忆相容的精确判据。`trace_probability_left_projection` 和 `trace_probability_right_projection` 针对任意共同写入分布保留两侧轨迹，点分布模式等于 T115 的确定核。指定随机模式每步正概率后继保标签，故有限期望守恒。同一两步左记录由两模式赋予 `1`、`9/16`。可单独实现的局部读数可能静态冲突，单边写入概率 `3/4` 对 `1/4` 可使后续转移无解。[共同模型](Examples/IntegratedGeneration.lean) · [守恒与反例](Examples/IntegratedGenerationBoundary.lean) · [隔离复验](ResearchLogs/2026-11-25-WP-I2-INTEGRATED-GENERATION.md)

### GCT-T117 共享历史的钟、信息、反馈与分支

`same_source_different_ticks` 及 `no_source_clock_recovers_history_tick` 给出完整状态相同而日期不同的合法见证。两个条件熵分别为 `h(3/4)>0` 和 `0`。两步记忆保留事件的可见策略得分为 `3/8+q/4`，其中 `q` 是在首条可见记录后选择真指令的概率。合法快照的两条分支先有相同读数，再以 `3/4`、`1/4` 的概率读真。同日相反记忆的拼接无共同见证。[时钟与分叉](Examples/IntegratedHistory.lean) · [条件信息](Examples/IntegratedInformation.lean) · [反馈](Examples/IntegratedFeedback.lean) · [隔离复验](ResearchLogs/2026-11-25-WP-I3-INTEGRATED-HISTORY.md)

### GCT-T118 同一可见记录下的设值判别

`ordinary_low_record_probabilities`、`clamped_low_record_probabilities` 分别核对自然及两个设值条件下的全记录律。自然时同一后处理保持等价，额外读取实际记忆能区分。设假后，共同记忆模型的独立样本中出现真端点的概率为零，直通模型的全假批次概率为 `(1/4)^n`。有理数枚举复算了六张概率表及旁路可复现的边界。[机制和完整概率表](Examples/IntegratedMechanism.lean) · [判别与重复](Examples/IntegratedMechanismBoundary.lean) · [排除协议、公开资料和隔离复验](ResearchLogs/2026-11-25-WP-P1-MECHANISM-COMPARISON.md)

### GCT-T119 可数支撑转移的原线有限轨迹

`GCT.Branching.CountableTrace.same_next_reading_iff_projected_traces` 比较匹配的原线指令词和初始读数，对状态和指令类型无有限性假设。每个转移是归一的 `PMF`，其支撑至多可数。`projected_trace_eq_iff_of_map` 核对给定原线转移与联合模型逐步投影的精确相容性。正例的每条转移有无限个正质量后继。延迟反馈反例从同一快照出发，第一步同律，第二步出现不同的完整读数列表。[Lean 源码](GCT/Branching/CountableTrace.lean) · [正反例](Examples/CountableTrace.lean) · [复验记录](ResearchLogs/2026-11-25-WP-L1-COUNTABLE-TRACE.md)

### GCT-T120 完整原线概率律由有限前缀唯一确定

`exists_unique_observed_trajectory_law` 从固定初态和归一可测的逐历史核构造唯一的原线路径律。`observed_trajectory_laws_eq_iff_prefix_laws_eq` 把完整等价化为所有联合前缀相等，隐藏状态类型可以不同。`feedback_alarm_at` 和 `feedback_ever_alarm` 给出微小反馈的精确累计例。独立验收核对了时间零、不同隐藏状态域和相同单时刻边缘的情形。[可测路径律源码](GCT/Branching/InfiniteTrace.lean) · [累积反例](Examples/InfiniteTraceFeedback.lean) · [复验记录](ResearchLogs/2026-11-25-WP-L2-INFINITE-TRACE.md)

### GCT-T121 紧致合法域中的无限尺度快照实现

`dated_snapshot_attainable_iff_finite_on_compact` 把日期纤维与各尺度纤维同时限制到既定紧致合法域。每有限尺度组有共同合法见证，恰等价于完整快照可实现。`dated_snapshot_attainable_iff_finite_on_compact_of_continuous` 在 Hausdorff 值域中由读出的连续性提供闭性。正例用不同长度的布尔前缀，非紧致反例用自然数阈值。[Lean 定理](GCT/Branching/SnapshotCompactness.lean) · [正反例](Examples/SnapshotCompactness.lean) · [独立复验](ResearchLogs/2026-11-25-WP-L3-SNAPSHOT-COMPACTNESS.md)

### GCT-T122 给定背景的条件预测增益

`gain_eq_sum` 将两种读出下的最佳 Brier 风险之差写成后验变动的加权平方和。`gain_eq_zero_iff` 刻画正质量格上的等号条件。`gain_eq_zero_of_deterministic` 与 `gain_eq_zero_of_conditional_independence` 给出确定读出和随机输入编码的零增益结论。三个有限算例分别核对背景代理、边缘独立的带噪异或及不改变最优分类误判率的置信度改善。零质量格和多对一编码有独立验收。[Lean 定理](GCT/Entropy/ConditionalBrier.lean) · [精确正反例](Examples/ConditionalBrier.lean) · [复验记录](ResearchLogs/2026-11-25-WP-C1-CONDITIONAL-BRIER.md)

### GCT-T123 多尺度共同初态

`exists_ambientLaw` 用归一纤维概率和可数路径核构造共同初态。零质量的行仍在规定纤维内。`exists_unique_initial_law_iff` 确认相邻投影相容的充要性，`closed_support_iff` 核对附加闭合法域上的全质量条件。正例采用禁止相邻真值的布尔前缀，非闭域反例采用最终恒假的路径和每层全真 Dirac 边缘。[内核构造](GCT/Branching/ProjectiveLawExtension.lean) · [存在、唯一与支持](GCT/Branching/ProjectiveInitialLaw.lean) · [正反例](Examples/ProjectiveInitialLaw.lean) · [独立复验](ResearchLogs/2026-11-25-WP-C2-PROJECTIVE-INITIAL-LAW.md)

### GCT-T124 共同可测转移与完整轨迹

`globalTransition` 由 T123 逐行构造，借有限柱集证明可测性，在相容序列上实现规定边缘。`globalTransition_unique` 核对全坐标唯一性。`scheduledTrajectoryKernel_map` 把单步相容扩展到包括时刻零的完整时间轨迹。`exists_common_trajectory` 结合初态和转移。统一模型验证日期、随机动作、动态冲突和公开读出不可辨识。[共同转移](GCT/Branching/ProjectiveTransition.lean) · [轨迹投影](GCT/Branching/ProjectiveTrajectory.lean) · [精确见证](Examples/ProjectiveTrajectory.lean) · [综合复验](ResearchLogs/2026-11-25-WP-C3-PROJECTIVE-TRAJECTORY.md)

### GCT-T125 个体记录对有限联合律的辨识

`eq_weights_of_leafPeelable` 逐次从只出现一次的左或右记录确定对应边的权重，并从两边边缘和消去。概率推论只判断允许边。三边正例和四边对角、非对角概率律证明了具体边界，后者在两人各自公平时同步相等事件分别有概率 1 和 0。[Lean 源码](GCT/Branching/JointRecordIdentifiability.lean) · [算例](Examples/JointRecordIdentifiability.lean) · [独立复验](ResearchLogs/2026-11-25-WP-O1-JOINT-RECORD-IDENTIFIABILITY.md)

### GCT-T126 联合记录的森林判据与必要补测

`leafPeelable_iff_isAcyclic` 以有限边上的最长路径证明森林可逐叶消去。`disjoint_laws_of_cycle` 沿任意简单环归一正、负两组权重。`identifiesJoint_iff_isAcyclic` 给出补测后的精确充要条件。六边环的算例核对只测无关原子仍不充分，补测环上的原子后可恢复。[充要条件](GCT/Branching/JointRecordForest.lean) · [正反例](Examples/JointRecordForest.lean) · [冻结复验](ResearchLogs/2026-11-26-WP-O2-JOINT-RECORD-FOREST.md)

### GCT-T127 跨时联合轨迹与竞争机制

`local_path_laws_agree` 和 `instantaneous_laws_agree` 核对所有指定日程下的完整个体路径及每一时刻配对律。`cross_time_agreement_probability` 给出 1 对 0 的事件。`local_action_at_two` 见证动作实际改变读数。`transfer_path_eq_joint_path` 则证明预置共同种子与同层传递的观测逐种子相同。[Lean 算例](Examples/SynchronizedTrajectory.lean) · [冻结复验](ResearchLogs/2026-11-26-WP-O3-SYNCHRONIZED-TRAJECTORY.md)

### GCT-T128 两段反馈的锐界与四臂固定构造

`compose_gap_eq_expectation` 对任意两个布尔响应将组合风险差写成同一类型的两段差值乘积期望。`riskGap_bounds` 在逐类型单调时给出同时响应比例的上下界。`exists_exact_arm_rates` 通过 16 类归一分布实现区间内任意组合风险差，同时保留四个给定臂率。正反例核对端点、独立响应、反单调、直接旁路与同层等价。[一般界限](GCT/Causality/TwoStageFeedback.lean) · [锐性构造](GCT/Causality/TwoStageFeedbackSharpness.lean) · [冻结复验](ResearchLogs/2026-11-26-WP-F1-TWO-STAGE-FEEDBACK.md)

### GCT-T129 代理校准与稳健回传区间

`proxy_gap_eq_mul`、`corrected_gap_error_le` 给出二值代理差与运输误差的定量关系。`proxy_true_bounds` 核对臂水平。`robust_interval_iff` 给出矩形结构差在有界观测偏差下的精确端点，`robust_interval_realizable_iff` 构造相应单调有限模型。[校准理论](GCT/Causality/FeedbackProxyCalibration.lean) · [区间理论](GCT/Causality/FeedbackRobustInterval.lean) · [复验记录](ResearchLogs/2026-11-26-WP-F2-PROXY-AND-ROBUST-INTERVAL.md)

### GCT-T130 匹配边缘下的两轮反馈识别

`matched_marginals`、`matched_both_true_sub` 和 `matched_joint_eq_iff` 给出同边缘、联合差和完全重合条件。`routed_input_overwrite_joint` 核对对实际输入的改设。`same_layer_joint_eq_controlled` 给出同层对照，`fixed_start_prefix_rounds` 用 T120 的前缀读数接口恢复两轮联合律。[Lean 源码](GCT/Causality/MatchedFeedback.lean) · [独立复验](ResearchLogs/2026-11-26-WP-F3-MATCHED-FEEDBACK.md) · [总协议](docs/FEEDBACK_VALIDATION_PROTOCOL.md)

### GCT-T131 有限自治实现与最少状态数

`finite_autonomous_realization_iff` 以全情形、全时刻尾序列集合的有限性刻画存在。`suffix_card_le_state_card` 与 `finite_autonomous_realization_with_suffix_card` 确定最少状态数。有限后续读出可作排除证书。[Lean](GCT/Causality/AutonomousTrace.lean) · [独立验收](docs/GCT_OPERATIONAL_CONVERGENCE.md#g1-自治状态与初始化)

### GCT-T132 实际输入表的单调可行域

`consistent_iff_exists_compatible` 给出存在条件。`compatible_value_iff` 和 `ambiguous_iff` 逐点核对相容布尔输出及两种完成的可行性。[Lean](GCT/Causality/MonotoneInputIdentification.lean) · [独立验收](docs/GCT_OPERATIONAL_CONVERGENCE.md#g2-单调输入表与采样边界)

### GCT-T133 有限域的共同合流

`pairwise_reunion_iff_shared_reunion` 重用 `SourceModel.run`。合并可合流一对使有限后继像集严格缩小，可以连接已经固定的动作串直到达标。有限三态与无限自然数构造给出两侧例子。[Lean](GCT/Branching/SharedReunion.lean) · [独立验收](docs/GCT_OPERATIONAL_CONVERGENCE.md#g3-共同合流与无限状态边界)

## 登记及升级规则

- 历史声明按复验进度独立登记。当前主命题可处于「候选」「库内待审」「待定义」「已验收」或「被反例否定」。现实猜想另记「经验待验证」。
- 每项登记：命题名称、完整前提及量词、作用范围、依赖项、正式 Lean 模块与声明名、源提交和历史来源、固定工具链、精确重现命令、CI 链接、基础依赖审计结果、反例/退化情形、独立审查人及遗留限制。
- 存在性条目必须有非空性核验：展示满足全部关键前提的实例或给出非空证明；若只有带假设的蕴含，不得把前提可满足性当成已成立。
- 重要定理进入「已验收」前，独立复核移除关键前提后的反例；若移除前提后仍成立，应记录更强命题或为何无需该前提。不能用例子、随机模拟或旧日志替代内核验证。
