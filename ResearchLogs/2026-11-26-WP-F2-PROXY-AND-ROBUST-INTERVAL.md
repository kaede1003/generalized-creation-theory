# WP-F2 代理校准与稳健回传区间（GCT-T129）

设 \(h_z\) 是上行输入臂 \(z\) 后实际中介为真的概率。以已知真值标定二值代理，将灵敏度记为 \(s\)、特异度记为 \(c\)。同一校准通道在两个上行臂、给定背景和真实中介位后保持稳定时，代理为真概率为

\[
v_z=(1-c)(1-h_z)+s h_z=(1-c)+J h_z,\qquad J=s+c-1.
\]

Lean 证明了两臂代理率差为 \(J(h_1-h_0)\)，也给出了每臂读数的可行范围 \([\min(1-c,s),\max(1-c,s)]\)。当 \(J\ne0\)，可逆推每臂真实率及其差。若估计代理差与 \(J\) 乘真实差之间的残差幅度至多为 \(\eta\)，则使用给定 \(J\) 校正后的误差至多 \(\eta/|J|\)。当 \(J=0\)，任意真实率的代理率均为 \(1-c\)，该读出无法辨识真实差。实际验收应同时公布两臂读数和差值。[Lean 校准证明](../GCT/Causality/FeedbackProxyCalibration.lean)

对校准迁移的失败对照把真实率固定为 `1/2`，灵敏度两臂均为 `9/10`，特异度从 `9/10` 变为 `7/10`。代理率从 `1/2` 变为 `3/5`，因此即使真实输入对应的中介率都相同，仍可出现 `1/10` 的代理差。

## 请求输入、实际输入与旁路

个体实际对系统给出的输入对应输出。实验把请求设值 \(z\)、实际设值 \(A\)、实际中介以及代理分别登记。若实际设值在每臂都与响应类型独立，且 \(u_z=P(A=1\mid z)\)，则 \(h_z=h_0^{\rm set}+u_zp\)，这里 \(p=h_1^{\rm set}-h_0^{\rm set}\)。代理差为 \(J(u_1-u_0)p\)。取 \(c=4/5,s=9/10\)、实际设值率 \(1/10,9/10\)、两臂准确设值下的真实率 \(1/5,7/10\)，得到代理率 \(3/8,131/200\)，差为 \(7/25\)。两率各减 \(1/4\) 后仍有相同的差，且第一臂低于校准允许的 \(1/5\)。

一半对象响应实际输入，另一半始终输出零。若设备只让不响应者收到请求输入，准确控制的风险差为 \(1/2\)，实际设值率差也为 \(1/2\)，但按请求分类的输出差为零。这时不能用两个差相乘。当类型相关的设值偏差无法额外识别，可以预先给出每臂设值失败率上界。固定同一总体和响应函数时，每臂输出期望偏差至多为该臂实际输入不同于请求输入的概率。两臂风险差的偏差可由两上界之和控制。总体与背景改变量须独立评估。

## 与端到端风险差比较

将上行和下行的结构风险差限制在预先给定区间，分别与 \([0,1]\) 求交。任一交集为空即没有满足声明模型的结构参数。设非空交集为 \([p_-,p_+]\)、\([q_-,q_+]\)，旁路、设值误差或其他已定界差异合计允许端到端读数 \(d\) 与结构风险差 \(r\) 相差 \(\varepsilon\)。由 WP-F1 的锐界，

\[
d\in\big[\max(-1,\max(0,p_-+q_--1)-\varepsilon),\
\min(1,\min(p_+,q_+)+\varepsilon)\big].
\]

在允许 \(p,q\) 在整个矩形内变化，且 \(d\) 只受 \(|d-r|\le\varepsilon\) 与取值域约束时，Lean 证明区间内每个读数均可实现。取 \(r\) 为 \(d\) 投影到结构范围，再取 \(p=\max(p_-,r),q=\max(q_-,r)\)。WP-F1 的有限类型构造实现这组参数和零基线臂率。若另指定非零基线、共用的校准参数或更细的旁路律，相应联合约束可能进一步缩小区间。

例如 \(p\in[9/20,11/20]\)、\(q\in[3/4,17/20]\)、\(\varepsilon=1/20\)，精确端到端区间为 \([3/20,3/5]\)。当区间跨过零，对允许偏差下效应的方向仍无法判定。若实际读数超出区间，该组前提至少有一项需修订。抽样误差应先用按共同独立单位计算的同时置信区间处理，校准迁移及旁路的确定性敏感性预算另外登记。[Lean 精确区间](../GCT/Causality/FeedbackRobustInterval.lean) · [第 4 条的输入与输出](../docs/GCT_FINAL_CLAIMS.md#第-4-条的输入与输出)

## 公开资料核查

Leiden PRSM Lab 的 OpenNeuro `ds007921` v1.0.0 是两名有经验练习者、四个会话的 Kundalini 冥想校准试点。预先固定了只复算时间安排、任务标签和观察单位。固定提交 `52a097b11f00ac797f4817609c95d406324ec02e` 中，20 个 BIDS 事件文件含 39 个区块，总计划时长 15,706 秒。13 次练习静息（YRS）先于指定脉轮任务，另一次 YRS 后接脉轮序列。两次影片运行都来自第一名练习者的同一个会话。应按 `trial_type` 识别任务。一些静息和影片区块的 `role` 被标作 `meditation`。按路径排序、以文件 SHA-256 和相对路径生成的事件清单摘要为 `e5570d03b9d1729aa7327769e12d302f0ac3c215f7115327a5c22f437df35587`。[固定版本任务说明](https://github.com/OpenNeuroDatasets/ds007921/blob/52a097b11f00ac797f4817609c95d406324ec02e/README#L22-L35) · [事件文件例](https://github.com/OpenNeuroDatasets/ds007921/blob/52a097b11f00ac797f4817609c95d406324ec02e/sub-01/ses-01/func/sub-01_ses-01_task-anahata_events.tsv)

复算只核对计划输入，无法从安排表判断决策、实际中介和终点。影像由 Git-annex 指向文件，探查 OpenNeuro 与 S3 的数据请求均收到 HTTP 403。该版本也未链接事前固定的影像判据、独立中介真值或反向排序。要重启影像问题，需要实际文件、事前固定的测量对比及顺序或生理控制。要重启跨层归因，还需独立中介标定、设值和终点记录。以下代码从固定数据版本复算事件安排。

~~~bash
git clone https://github.com/OpenNeuroDatasets/ds007921.git
git -C ds007921 checkout --detach 52a097b11f00ac797f4817609c95d406324ec02e
cd ds007921
python3 - <<'PY'
from collections import Counter
from csv import DictReader
from decimal import Decimal
from hashlib import sha256
from pathlib import Path

files = sorted(Path('.').glob('sub-*/ses-*/func/*events.tsv'))
manifest = sha256()
by_label = Counter()
by_seconds = Counter()
by_sequence = Counter()
for path in files:
    manifest.update(f'{sha256(path.read_bytes()).hexdigest()}  {path.as_posix()}\n'.encode())
    with path.open(newline='') as handle:
        rows = sorted(DictReader(handle, delimiter='\t'), key=lambda row: Decimal(row['onset']))
    labels = tuple(row['trial_type'] for row in rows)
    by_sequence[labels] += 1
    by_label.update(labels)
    for row in rows:
        by_seconds[row['trial_type']] += Decimal(row['duration'])
assert manifest.hexdigest() == 'e5570d03b9d1729aa7327769e12d302f0ac3c215f7115327a5c22f437df35587'
assert (len(files), by_label.total(), by_seconds.total()) == (20, 39, 15706)
assert sum(by_sequence['YRS', label] for label in ('Ajna', 'Anahata', 'Manipura', 'Sahasrara')) == 13
assert by_sequence['YRS', 'YCS'] == 1 and by_sequence['moviesx', 'moviesy'] == 2
print(sorted(by_label.items()), sorted(by_seconds.items()))
PY
~~~

## 独立 Lean 验收输入

输入 SHA-256 为 `e22aa770e1686152f4c1b0413c91fb93d032c519b810a54899e41300060ed676`。输入送入 `lake env lean --stdin -DwarningAsError=true`。

```lean
import GCT.Causality.FeedbackProxyCalibration
import GCT.Causality.FeedbackRobustInterval

open GCT.Causality.FeedbackProxyCalibration
open GCT.Causality.TwoStageFeedback

example :
    proxyTrue (4/5) (9/10) (1/4) = 3/8 ∧
    proxyTrue (4/5) (9/10) (13/20) = 131/200 := by
  norm_num [proxyTrue]

example {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1) :
    proxyTrue (4/5) (9/10) h ≠ 1/8 := by
  intro incompatible
  have range := (proxy_true_bounds (4/5) (9/10) h lo hi).1
  rw [incompatible] at range
  norm_num at range

example (h₀ h₁ : ℝ) :
    proxyTrue (3/5) (2/5) h₁ = proxyTrue (3/5) (2/5) h₀ := by
  apply proxy_true_eq_of_zero_slope
  norm_num [proxySlope]

example (trueGap : ℝ)
    (bound : |(-3/5 : ℝ) - proxySlope (1/10) (1/5) * trueGap| ≤ 1/20) :
    |(-3/5 : ℝ) / proxySlope (1/10) (1/5) - trueGap| ≤ 1/14 := by
  have estimate := corrected_gap_error_le (1/10) (1/5) (-3/5) trueGap (1/20)
    (by norm_num [proxySlope]) bound
  rw [show proxySlope (1/10) (1/5) = -7/10 by norm_num [proxySlope]] at estimate ⊢
  rw [abs_of_neg (by norm_num : (-7/10 : ℝ) < 0)] at estimate
  norm_num at estimate ⊢
  exact estimate

example (d : ℝ) :
    (∃ p ∈ Set.Icc (9/20 : ℝ) (11/20), ∃ q ∈ Set.Icc (3/4 : ℝ) (17/20),
      ∃ r ∈ Set.Icc (max 0 (p + q - 1)) (min p q),
        d ∈ Set.Icc (-1 : ℝ) 1 ∧ |d - r| ≤ 1/20) ↔
    d ∈ Set.Icc (3/20 : ℝ) (3/5) := by
  have bounds := robust_interval_iff (pl := 9/20) (pu := 11/20) (ql := 3/4) (qu := 17/20)
    (ε := 1/20) (d := d) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [max_def, min_def] at bounds ⊢
  exact bounds

example : ∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
    ResponseMonotone f ∧ ResponseMonotone g ∧
    armRate law f false = 0 ∧ armRate law g false = 0 ∧
    armRate law f true ∈ Set.Icc (9/20 : ℝ) (11/20) ∧
    armRate law g true ∈ Set.Icc (3/4 : ℝ) (17/20) ∧
    (3/5 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
    |(3/5 : ℝ) - riskGap law (composeStages f g)| ≤ 1/20 := by
  apply (robust_interval_realizable_iff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [Set.mem_Icc, max_def, min_def]

example :
    proxyTrue (7/10) (9/10) (1/2) - proxyTrue (9/10) (9/10) (1/2) = 1/10 := by
  norm_num [proxyTrue]
```

## 冻结复验

从证明源树 `1177b9e80e9c5fc703dd040e6a2a0ba9b6e1c066` 归档进行全库构建。Lean 源码检查通过 318 个文件、317 个模块，独立输入的 7 个断言通过。两个新增模块的 12 个声明通过基础公理白名单审计。区块清单在固定公开数据提交上由两份独立读法复算一致。
