# 数学首版核心问题与验收范围

数学首版以各层能否由共同合法源态和统一生成规律实现为主问题，基准为 `e21410ed9f34457e96bdbc7e89000a373d3e85a8`。基础见证采用有限合法状态和有限操作表，包括确定性演化与归一化随机演化。一般类型、连续性及无限关系的既有定理沿用各自的前提。此处规定首版的验收问题，各项已证明范围以定理台账为准。表中的 H 编号指向研究假说的数学部分，现实对应按各自的观测和证据条件登记。[总目标](../ROADMAP.md) · [研究章程](../RESEARCH_CHARTER.md) · [假说登记](../HYPOTHESES.md) · [定理台账](../THEOREM_REGISTER.md) · [T113 共同分布](../ResearchLogs/2026-11-25-WP-U1-OBSERVATION-COUPLING.md) · [T114 共同转移](../ResearchLogs/2026-11-25-WP-U2-CONTROLLED-COUPLING.md) · [T115 确定性轨迹](../ResearchLogs/2026-11-25-WP-I1-DETERMINISTIC-TRACE.md) · [T116 共同生成](../ResearchLogs/2026-11-25-WP-I2-INTEGRATED-GENERATION.md) · [T117 共同历史](../ResearchLogs/2026-11-25-WP-I3-INTEGRATED-HISTORY.md) · [T118 机制对照](../ResearchLogs/2026-11-25-WP-P1-MECHANISM-COMPARISON.md) · [首版冻结复验](../ResearchLogs/2026-11-25-WP-R1-MATHEMATICAL-V1.md)

| 基础模块 | 首版核心问题及验收标准 | 已有依据与待补环节 |
| --- | --- | --- |
| 源态（H01） | 至少两个可区分合法状态和一个可见非恒等更新。分别验证各层独立给定的约束何时有共同见证，何时相互冲突。 | T017 给出非平凡合法状态转移，T024 给出已知源态的联合读出限制。T113 从两个有限边缘分布给出了反向存在判据。[源态接口](../GCT/SourceState/Basic.lean) · [确定性共享例](../Examples/Integrated.lean) · [分布正反例](../Examples/ObservationCoupling.lean) |
| 生成算子（H15） | 确定动作按有限词复合，随机转移逐行归一化。由局部规律构造共享转移时须保持合法域和所声明的边缘轨迹。 | T015、T032 检验复合及偏作用，T111 对同原线起始读数及匹配的原线指令与读数记录，将有限轨迹概率保持等价为逐步下一读数律相容。T114 要求每个共同指令和每个合法共同起点的下一共同读数同分布，精确边缘转移保持各侧固定指令下的轨迹。T115–T116 把确定运行接入同一概率轨迹接口，并在共享记忆模型核对两种生成模式。[生成复合](../GCT/Generator/Basic.lean) · [概率投影](../GCT/Branching/ProbabilisticProjection.lean) · [共同转移正反例](../Examples/ControlledObservationCoupling.lean) |
| 最小源态与恢复（H11、H04） | 给定允许的操作和观察，明确能从完整响应恢复的目标及其等价意义。至少核对一个可恢复目标和一个观测等价下不可恢复的目标。 | T011、T049、T050 给出因子化、最小细化及确定性有限界。共同源的两层读数一起确定 `(x,m,t)`，单看左层的任意轨迹仍可隐藏标签。[响应商](../GCT/SourceState/Response.lean) · [恢复正反例](../Examples/Response.lean) · [共同读出恢复验收](../ResearchLogs/2026-11-25-WP-I3-INTEGRATED-HISTORY.md#隔离复验) |
| 内部时间（H02、H12） | 以因果边或历史读出显式定义时间。给出一个与合法演化相容的内部钟，以及日期或单一钟读数无法区分历史的边界。 | T012、T025、T110 处理恢复、分支局部钟与快照日期。T117 的合法历史钟逐步递增，两个相同完整状态可在不同记录日期出现。[因果钟](../GCT/Time/CausalClock.lean) · [同状态异日期反例](../Examples/IntegratedHistory.lean) |
| 熵与秩序（H03） | 在同一概率实例上定义一个条件信息量。说明哪种粗化或细化改变它，核对等号条件。 | T018、T031 分别给出有限纤维计数和条件 Shannon 熵判据。T117 的下一可见位条件信息熵在加入记忆读出后归零。[多类条件熵](../GCT/Entropy/Categorical.lean) · [同一基准的两类条件熵](../Examples/IntegratedInformation.lean) |
| 层级与投影（H04、H14） | 定义至少两种不同读出及其共同信息。分别检验联合实现以及确定性或有限概率更新在指定读出上的相容性。 | T022、T045、T048、T057 分别处理动作下降、信息序、关系相容和概率相容。联合实现与动力学下降各自需要证明。[确定性下降](../GCT/Hierarchy/Dynamics.lean) · [观察信息序](../GCT/Hierarchy/ObservationOrder.lean) · [粗读出失败](../Examples/ProjectedDynamics.lean) |
| 广义能量与不变量（H13） | 为实例指定状态量及所用单位或抽象数值域，核对逐步守恒、通量平衡或随机期望守恒。给出一个所选条件失效时的具体反例。 | T013、T027、T061–T062 给出确定性守恒、有限账本及随机矩判据。T116 以标签为共同模型的守恒量。经验能量对应需独立的物理测量。[不变量](../GCT/Energy/Invariant.lean) · [守恒与冲突见证](../Examples/IntegratedGenerationBoundary.lean) · [期望守恒反例](../Examples/ExpectedInvariant.lean) |
| 因果反馈与动力学（H05、H16） | 明确先写入、再返回的时序和允许干预，描述普通读数相同的竞争解释。给出预先指定的可区分干预和一个旁路或隐藏状态反例。 | T042、T060、T112 处理独立设值、公开历史控制及有限反馈。T117 给出两种读出策略的两步差异，T118 给出自然记录等价的备选机制及独立设值的区分条件。[公开历史反馈](../GCT/Causality/ProbabilisticFeedback.lean) · [两种反馈策略](../Examples/IntegratedFeedback.lean) · [设值旁路反例](../Examples/HierarchicalFeedback.lean) |
| 分支与继承（H06） | 从同一合法快照给出不同的后续输入。验证共同规律或不变量的继承，并说明何时原线不变，何时共享状态会破坏独立性。 | T021、T109–T111 给出继承、快照充分性和原线轨迹判据。T117 给出同一合法快照的延迟可见分叉及同日拼接失败。[分支继承](../GCT/Branching/History.lean) · [同一快照正反例](../Examples/IntegratedHistory.lean) · [原线判据](SNAPSHOT_BRANCHING.md) |
| 统一实现（H01、H14、H15） | 用同一合法域和共同行为约束连接上列模块。交付确定性和非退化随机见证，给出跨模块条件定理及删去关键条件的反例。 | T014、T024、T046 支持关系实现、联合见证与连续降级。T113–T114 已验证两层的共同分布和受控共同转移，并给出重叠边缘相同但无共同三元律的反例。T116–T117 在同一八状态模型连接两种生成、观测、时间、控制和分叉。T118 在同一基准验收竞争解释、排除规则及证据范围。[实现关系](../GCT/Realization/Relation.lean) · [三层冲突](../Examples/TripleObservationCoupling.lean) · [首版总报告](RESEARCH_DELIVERY.md) |

## 首版验收

在共同见证中，至少排除一种各层单独允许的联合结果。明确候选模型可访问哪些测量或干预，根据相同的输入和观测接口给出可复跑的差异预测及等价边界。各模块固定问题和适用域后，以已有定理、所补证明及反例作为完成依据。更一般的尺度依据单独的问题和可验证增量立项。现实应用的证据仍按自己的测量、竞争解释和独立数据核验。[工作包](../WORK_PACKAGES.md) · [应用证据范围](APPLICATION_CATALOG.md)
