# WP-F3 自身回传与独立匹配回放（GCT-T130）

第一轮输出 \(Y_1\) 为真的概率记 \(m\)，第二轮实际输入 \(X_2\) 给定为 0 或 1 时，输出 \(Y_2\) 为真的概率分别为 \(a_0,a_1\)。在同一背景和具有正概率的记录上，假定给定 \(X_2\) 后的第二轮响应律在两个策略中相同，且不再随 \(Y_1\) 改变。自身回传取 \(X_2=Y_1\)。回放取独立于 \(Y_1\) 的预录输入 \(P\)，其分布和 \(Y_1\) 相同。在数学模型中，两轮的单时刻边缘均匹配，预先指定的同试次事件 \(Y_1=Y_2=1\) 的概率差为

\[
P_{\rm live}(1,1)-P_{\rm replay}(1,1)=m(1-m)(a_1-a_0).
\]

Lean 证明两个完整二元联合律相同，恰好当 \(m=0\)、\(m=1\) 或 \(a_0=a_1\)。给两臂同一固定时刻零读数，将归一的二元联合律嵌入非负整数时刻路径。T120 的前缀接口从时刻二的联合读出恢复上述完整二元律。第二轮之后沿用最后读数，此延拓是测试模型的设定。[联合律、同边缘和路径接口](../GCT/Causality/MatchedFeedback.lean) · [Lean 算例](../Examples/MatchedFeedback.lean)

## 预定事件与竞争解释

复制通道在公平第一轮下给出 \(1/2\) 对 \(1/4\)。含普通噪声的版本取 \(m=1/2,a_0=1/10,a_1=9/10\)。各臂两轮边缘均为公平位，自身回传与独立回放的联合为真概率分别为 \(9/20\)、\(1/4\)。差为 \(1/5\)。负响应也允许，差的符号随通道差改变。

共同潜因 \(U\) 同时产生第一轮读数并影响第二轮，即使第一轮读数没有传回，也可得到与自身回传相同的完整被动联合律。当只把第二轮实际输入设成 0 并保留第一轮的历史记录时，沿输入作用的噪声模型预测联合为真概率降为 \(1/20\)。仍由潜因驱动的模型预测保持 \(9/20\)。这里改设的是送达的输入。Lean 另外证明了第一轮可见位随设值一起固定的版本，比较的是第二轮边缘而非同一联合事件。

还有一个同层机制以同层状态坐标存储实际输入。对每种由第一轮读出指定的二值输入策略，它给出同一联合律。这样即使确认输入确实影响下轮输出，仍需独立界定中介、直接设值和通道隔离，才能解释为跨层反馈。合成控制全部可用标准 Python 的精确有理数重跑。[合成复算程序](../scripts/replay_feedback_validation.py) · [实施协议](../docs/FEEDBACK_VALIDATION_PROTOCOL.md)

第二轮若同时依赖未控制的第一轮背景，两臂边缘匹配可能失效。例如两臂都使用 \(Y_2=X_2\mathbin{\mathrm{XOR}}Y_1\)，第一轮为公平位。自身回传使 \(Y_2\) 恒为零，独立回放使 \(Y_2\) 为公平位。实测按实际设值臂校验 \(a_0,a_1\)，并核对同一实际设值下第二轮结果是否仍依赖第一轮读数。

## 公开材料的停止点

- **Crookes 的四次 D. D. Home 实验。** Flammarion 1909 年版收录了 Crookes 第一人称报告的节录。弹簧秤的指针把板张力转成钟驱动玻璃上的轨迹。实验 I–IV 改变接触方式和距离，有些记录在 Home 发出信号后启动。所查记录有同一装置的重复输出，但没有上一轮输出被送入下一轮的记载，也没有对照臂。机械耦合、时钟和提示时序、试次选择均可改变结果。当前只核对仪器、记录位置与协议。固定文本的 SHA-256 为 `7795b5e60376cb1e63d4fad68874b94953ded1a7ac4450c3403fbf5cf580cb41`。[记录装置](https://github.com/GITenberg/Mysterious-Psychic-ForcesResearch-Together-with-Those-of-Other-European-Savants_39279/blob/01a604e5206ee13569272994f83810e0bf58d34e/39279.txt#L11935-L11971) · [四次实验](https://github.com/GITenberg/Mysterious-Psychic-ForcesResearch-Together-with-Those-of-Other-European-Savants_39279/blob/01a604e5206ee13569272994f83810e0bf58d34e/39279.txt#L12007-L12052)
- **Mind Influence Lab 的实时和缓冲随机数协议。** 公开说明提供逐次取数和会话开始时批量预取，并允许切换到本地熵源。预取随机数的读法未规定它有与第一轮输出相同的分布，也无随机选择上一轮输出作为下轮输入的规则。公开提交格式排除原始流，此固定提交的公开结果目录只有说明。平台、实际来源、延时与时间段均需检查。说明文件和提交说明的 SHA-256 分别为 `a224295d5c3d3ea0ca363e9ece3d83d20b7f71ba49282ea2647dfaec0139008e` 和 `c023825d67306d0abc0c1a51472c37097ff27eab610d169bb005effc72cdbacc`。[作者协议](https://github.com/WickedDarko/mind-influence-lab/blob/2771eef68a98d948769ec8b7340df427caf19076/README.md#L24-L48) · [原始记录和公开字段的区别](https://github.com/WickedDarko/mind-influence-lab/blob/2771eef68a98d948769ec8b7340df427caf19076/data/submissions/README.md#L29-L63)

两项材料的轮次、输入和对照不足，未作联合频率或异常效应估算。重启需要包含全部试次的独立记录，给出试次配对、随机分组、第一轮输出、回传与预录来源、实际送达的第二轮输入、第二轮结果及时间顺序。古代或近代个案的第一个可核查问题仍是到底记录了什么。

## 独立 Lean 验收输入

输入 SHA-256 为 `a0bb3e9b8b895b370818b9550258284f52ec821f8edc91767c8d8bcb154cae5f`。输入送入 `lake env lean --stdin -DwarningAsError=true`。

```lean
import Examples.MatchedFeedback

open GCT.Branching GCT.Causality GCT.Causality.MatchedFeedback GCT.Entropy
open MeasureTheory

noncomputable def half : BinaryLaw := binaryDistribution (1/2) (by norm_num) (by norm_num)

noncomputable def noisy : Bool → BinaryLaw
  | false => binaryDistribution (1/10) (by norm_num) (by norm_num)
  | true => binaryDistribution (9/10) (by norm_num) (by norm_num)

example :
    (selfJointLaw half noisy).mass (true, true) = 9/20 ∧
    (matchedJointLaw half noisy).mass (true, true) = 1/4 := by
  constructor
  · norm_num [selfJointLaw, half, noisy, binaryDistribution]
  · norm_num [matchedJointLaw, prerecordedJointLaw, independentBinaryPair, mixture,
      Fintype.sum_bool, half, noisy, binaryDistribution]

example :
    (prerecordedJointLaw half (pointDistribution false) noisy).mass (true, true) = 1/20 ∧
    (commonCauseJointLaw half noisy).mass (true, true) = 9/20 := by
  rw [routed_input_overwrite_joint, common_cause_joint_eq_self]
  norm_num [selfJointLaw, half, noisy, binaryDistribution]

example (channel : Bool → BinaryLaw) :
    selfJointLaw (pointDistribution false) channel = matchedJointLaw (pointDistribution false) channel ∧
    selfJointLaw (pointDistribution true) channel = matchedJointLaw (pointDistribution true) channel := by
  exact ⟨(matched_joint_eq_iff _ _).2 (.inl (by simp [point_distribution_mass_of_ne])),
    (matched_joint_eq_iff _ _).2 (.inr (.inl (by simp)))⟩

example (prior flat : BinaryLaw) :
    selfJointLaw prior (fun _ => flat) = matchedJointLaw prior (fun _ => flat) :=
  (matched_joint_eq_iff _ _).2 (.inr (.inr rfl))

example (prior : BinaryLaw) (plan channel : Bool → BinaryLaw) :
    sameLayerJointLaw prior plan channel =
      selfJointLaw prior (fun first => mixture (plan first) channel) :=
  same_layer_joint_eq_controlled prior plan channel

example :
    ((pathPrefixLaw (fixedStartTrajectoryLaw false (selfJointLaw half noisy)) 2).map
      roundReadouts) {(true, true)} = ENNReal.ofReal (9/20) := by
  rw [fixed_start_prefix_event]
  norm_num [selfJointLaw, half, noisy, binaryDistribution]
```

## 三包冻结复验

固定证明源树 `f5508af825ee0d6d40ddc0ef8449058065d27728`，从空项目构建目录以 Lean 4.19.0 重新构建 319 个项目模块。9 个依赖检出逐个匹配清单，6 份验收输入的摘要一致，31 个独立断言全部通过。全库依赖的并集由 Lean 的相同遍历检查，5,538 个声明均在白名单内。新模块另外逐项复核了 198 个声明。合成有理数对照和源文件校验通过。[复验程序](../scripts/replay_feedback_round.sh) · [三包协议](../docs/FEEDBACK_VALIDATION_PROTOCOL.md)

独立审计最初定位到读出函数的编译器生成符号。将只用于证明的 `roundReadouts` 声明为 `noncomputable` 后重新冻结。构建与后续复验在同一个冻结目录分段完成，模块清单只包含项目模块，`lakefile.lean` 仍作为配置单独核对。
