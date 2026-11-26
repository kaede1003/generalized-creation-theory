# 目标 3 · 采集对时怎样改变联合历史判据

从 `2e8beb2` 接续。动力计可核对整行时间递增，气动肌肉记录的是循环周期。这里量化当实际中介传感器和独立输出通道有对时误差时，哪些名义历史距离仍能形成保守判据。[硬件时钟复验](2026-11-26-WP-T3-HARDWARE-TIMESTAMP-AUDIT.md)

## 配准与测量界

固定相对输出时钟的名义网格 \(s_k\)。第 \(z\) 臂的实际中介轨迹是 \(V_z(s)\)，想对齐的真实历史坐标为 \(H_z(k)=V_z(s_k)\)。记录 \(R_z(k)\) 采自时刻 \(\tau_z(k)\)。独立校准给出相对时标偏差 \(|\tau_z(k)-s_k|\le\delta_z\)、测量幅值误差 \(|R_z(k)-V_z(\tau_z(k))|\le\eta_z\)，以及原始物理信号的非降变化模 \(\omega_z\)，即相距至多 \(\delta\) 的采集值相差至多 \(\omega_z(\delta)\)。量随臂及上下文预定，越界试次计入例外。无漏读时，取
\[
\epsilon_z=\omega_z(\delta_z)+\eta_z,\qquad
\|H_0-H_1\|_\infty\le\|R_0-R_1\|_\infty+\epsilon_0+\epsilon_1.
\]
逐坐标应用三角不等式即可。Lean 检验该逐坐标约束。若模型作用于连续时间整段轨迹，则采样网格外还要用独立的插值约束；覆盖半径 \(r\) 可再加入 \(\omega_0(r)+\omega_1(r)\)。测量为已滤波值时，\(\eta_z\) 或 \(\delta_z\) 须覆盖实际响应，或用校准过的滤波历史明确定义中介。

代入上包的两臂线性判据。以观测历史 \((i,j)\) 作为分组标签，用成本
\[
\widehat c_{ij}=\min\{1,L(d(i,j)+\epsilon_0+\epsilon_1)\}
\]
松弛每对干净质量对应的成功差上界。这要求条件均值 \(q_t\) 对实际历史已成立，在按报告历史和校准状态分组后仍成立。例如校准读数由试次类型和独立于输出噪声的测量过程确定。时间先后不足以保证这种条件均值。把通过全部独立监测的试次设为干净质量，越界、漏采、旁路和读出失败合并到独立例外预算，求松弛模型的最少例外率。若它仍超过上界，可以排除指定模型及校准组合。若通过，可能有其他跨时约束或共同物理范围收紧联合格，结论停留在松弛集的可行性。[原联合历史判据](2026-11-26-WP-T3-JOINT-HISTORY-READOUT.md)

## 边界见证

同报告值可掩盖真实差。取单坐标时刻 0，两轨迹为 \(V_0(s)=s+3/16\)、\(V_1(s)=s-3/16\)。两臂分别在 \(-1/8\)、\(1/8\) 采集，幅值误差分别为 \(-1/16,+1/16\)，报告均为零。真实历史相差 \(3/8\)，恰好达到两臂误差界之和。一个共同的单位斜率截断响应可给出两臂事件率 \(3/8,0\)，全是干净类型。若误用零名义成本，则会判至少有 \(3/8\) 例外。

缺少信号变化界时，任意短对时误差也可掩盖全量阶跃。取 \(V_0(s)=\mathbf1_{s\ge0}\)、\(V_1(s)=0\)，让第一臂在任意负时刻采样。两报告同为零，真实目标时刻仍相差 1。这需要独立限制变化速度、标记跃迁窗口或校准采样实时性。

边缘加和放宽有时严格偏大。若两臂报告均为零，状态必非负，幅值误差各不超过 \(1/4\) 而无时偏，真实状态均在 \([0,1/4]\)。对单位斜率，成本加和容许 \(1/2\)，但真实干净差至多 \(1/4\)。实测两臂率差若为 \(1/2\)，真实限制至少需 \(1/3\) 例外，而放宽判据允许零例外。用 \(2/3\) 干净质量达到差 \(1/4\)，其余达到差 1，可达真实界。可量化传感器取值范围时，应将其一并纳入允许历史。

测量误差若与输出噪声相依，条件分组也可能误判。令真实两历史为 \((0,0)\)、\((1/4,0)\)，纯中介概率为第一坐标加 \(1/4\) 再截断到 \([0,1]\)。两臂概率为 \(1/4,1/2\)。第一臂报告第一坐标恒为 \(1/16\)，第二坐标取 \(\pm1/16\)，符号由共同前置噪声决定，正号恰好对应第一臂成功。第二臂恒报告 \((3/16,0)\)。两臂幅值误差都不超过 \(1/16\)。若把两种第一臂报告当作外生类别，放宽成本等于 \(1/4\)，无例外时第二臂成功率至多 \(1/4+(3/4)(1/4)=7/16\)，会误判需要例外。只有明确校准噪声不改变按层分组的条件均值，才适用上述推断。

## 真实先后与后续资料

名义时标 \(\hat t_A,\hat t_B\) 只能在 \(\hat t_B-\hat t_A\) 严格大于独立相对误差界时保证事件 A 早于事件 B。两事件若分别有绝对误差 \(\delta_A,\delta_B\)，可用其和作保守界。校准为共同时间基准时优先用相对误差。链条要分别核对请求、确认送达、历史窗口开始和末尾、独立输出。要记录来源时钟、触发或同步脉冲、每通道采集时标、偏移漂移抖动、滤波缓冲延时、数据缺口以及分配清单。循环周期和共同的表格行仅给出名义索引。

下一数学路线用分配前已记录、两臂共享的背景变量限制未知历史的配对。现实线只追加具备新校准字段的来源，累计记录的同类缺口无需重搜。

## 复验

使用 Lean 4.19.0，将代码块依次保存为 `RecordingAcceptance.lean`、`RecordingAudit.lean`、`verify_recording_budget.py`。Python 的有理数复算覆盖等号、跳变、先后误差和严格放宽的见证。

~~~bash
lake --no-cache build GCT.Causality.HistoryRecordingBudget
lake env lean --stdin -DwarningAsError=true < /path/to/RecordingAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/RecordingAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_recording_budget.py
~~~

~~~lean
import GCT.Causality.HistoryRecordingBudget

open GCT.Causality.HistoryRecordingBudget

example :
    |(3 / 16 : ℝ) - (-3 / 16)| ≤ 0 + (1 / 8 + 1 / 16) + (1 / 8 + 1 / 16) := by
  have h := abs_true_gap_le_reported_gap
    (fun arm => if arm then -3 / 16 else 3 / 16)
    (fun arm => if arm then -1 / 16 else 1 / 16)
    (fun _ => 0) (fun _ => 1 / 8) (fun _ => 1 / 16)
    (by intro arm; cases arm <;> norm_num [abs_div])
    (by intro arm; cases arm <;> norm_num [abs_div])
  simpa using h

example (target : Bool → ℝ) :
    |target false - target true| ≤ |target false - target true| + (0 + 0) + (0 + 0) := by
  exact abs_true_gap_le_reported_gap target target target (fun _ => 0)
    (fun _ => 0) (by intro arm; simp) (by intro arm; simp)
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.HistoryRecordingBudget

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.HistoryRecordingBudget then
      for foundation in ← collectAxioms decl do
        unless foundation == `propext || foundation == `Quot.sound ||
            foundation == `Classical.choice do
          throwError m!"{decl} depends on {foundation}"
      count := count + 1
  if count == 0 then throwError "No declarations from the target module."
  logInfo m!"Checked {count} new declarations."
~~~

~~~python
from fractions import Fraction as F

delta = F(1, 8)
eta = F(1, 16)
first = lambda t: t + delta + eta
second = lambda t: t - delta - eta
reported = (first(-delta) - eta, second(delta) + eta)
target = (first(0), second(0))
allowance = abs(reported[0] - reported[1]) + 2 * (delta + eta)
assert reported == (0, 0)
assert target == (F(3, 16), F(-3, 16))
assert abs(target[0] - target[1]) == allowance == F(3, 8)
response = lambda x: min(F(1), max(F(0), x + delta + eta))
assert (response(target[0]), response(target[1])) == (F(3, 8), 0)

jump = lambda t: int(t >= 0)
for exponent in range(1, 17):
    skew = F(1, 2**exponent)
    assert jump(-skew) == 0 and jump(0) == 1

delivery, outlet = F(35, 1000), F(42, 1000)
residual_skew = F(8, 1000)
assert outlet - delivery - residual_skew == F(-1, 1000)
assert outlet + F(2, 1000) - delivery - residual_skew == F(1, 1000)
print("Clock-corrected cost 3/8 is attainable. Jump and temporal-order witnesses passed.")

# With nonnegative states and reports fixed at zero, the possible states are in [0, 1/4].
# Summing recording radii allows 1/2, but the actual feasible clean difference is 1/4.
expanded_cost, actual_cost = F(1, 2), F(1, 4)
observed = F(1, 2)
exception = (observed - actual_cost) / (1 - actual_cost)
assert observed <= expanded_cost and exception == F(1, 3)
assert (1 - exception) * actual_cost + exception == observed
print("Range-aware minimum exception 1/3 can exceed the expanded-pair LP's zero.")

reported_h1 = (F(3, 16), 0)
reported_h0 = [(F(1, 16), F(1, 16)), (F(1, 16), F(-1, 16))]
assert {max(abs(a - b) for a, b in zip(r, reported_h1)) + F(1, 8)
        for r in reported_h0} == {F(1, 4)}
assert F(1, 4) + F(3, 4) * F(1, 4) == F(7, 16) < F(1, 2)
~~~

新模块、两项独立 Lean 输入、总导入和局部基础依赖检查均通过。数学证据与公开硬件归档的准入仍独立登记。
