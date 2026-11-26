# 目标 4 · 同一因果输入的一步与两步组合检验

从 `37f90bc` 接续。目标 4 以同一完整实际输入能否给出不随日期变化的输出为问题。若声明的输入确实是充分的实际状态，且每时段重复同一固定物理操作，短时转移还须与直接测得的长时转移相容。本包把这一点变成可拒绝的二元检验。[第 4 条的输入与输出](../docs/GCT_FINAL_CLAIMS.md#第-4-条的输入与输出)

## 操作化假设

声明可复位的二元输入状态与固定物理步长 \(\tau\)。实际重复同一命令。每一步都以已声明状态充分决定下一步条件律，且两步使用同一个随机转移矩阵 \(K\)。这是假设完整状态下的齐次 Markov 实现。分别随机分配起始状态、日期／实验区块以及直接观测 \(\tau\) 或 \(2\tau\) 的读出时限。新的起始状态和实际传感时间需独立验证。若中间读出会改变系统，应分别用独立的短、长试次。

直接两步核 \(R\) 必等于 \(K^2\)。这比相同实际输入在各日期短时响应一致多一个必要条件。若只接受任意时限各有一张输出表，未要求中间状态充分及同样的实际命令，就不能推出这条组合约束。其拒绝结论针对已声明状态和齐次规则。将拒绝归到日期变化需要独立排除遗漏历史与时限差异。[时间对齐与既有第 4 条](../docs/GCT_FINAL_CLAIMS.md#第-4-条的输入与输出)

## 二元精确判据

记短核两方向翻转率为 \(x,y\)，两步直接读出翻转率为 \(a,b\)。则
\[
a=x(2-x-y),\quad b=y(2-x-y),\quad
a+b=1-(1-x-y)^2.
\]
因此无论单步是否可测，给定有效二元长核，存在同一短核的充要条件是 \(a+b\le1\)。充分性可取 \(r=\sqrt{1-a-b}\)，\(x=a/(1+r)\)、\(y=b/(1+r)\)。两数均在单位区间内，和为 \(1-r\)，代入可还原长核。Lean 核验这一充要条件，包括边界。

只有长核时，若给出两行各自同时有效的翻转率区间 \(I_a,I_b\)，存在相容同一短核当且仅当两下端之和不超过 1（区间先与 \([0,1]\) 取交且非空）。短核也已测时，还需符合两行共同区间 \(I_x,I_y\)。对候选和 \(s=x+y<2\)，分别取
\[
J_x(s)=I_x\cap I_a/(2-s),\qquad J_y(s)=I_y\cap I_b/(2-s).
\]
存在相容短核当且仅当有 \(s\in[0,2)\) 使两交集非空，且 \(s\) 落在它们的区间和内，或另有 \(x=y=1\) 与长核两个零翻转率均相容。此判据假设观测可行域确为所列区间。若多个日期测了短核，两短行区间先各自取交，检验同一个短核。独立定界的读出、实际制备或时钟误差应进入可行区间。

## 平稳但短长不相容的反例

用当前两位寄存器 \((x,y)\) 构造真实齐次系统。每步更新为 \((y,z)\)，其中 \(z\) 以 \(3/4\) 的概率等于 \(1-x\)，以 \(1/4\) 等于 \(x\)。四状态初始均匀，各列合计为 1，故分布一直平稳。外部只读第一位，则任一日期的单步核两行都均匀。直接两步翻转率却在两方向均为 \(3/4\)；合计 \(3/2\) 且行列式为 \(-1/2\)。因此该二元描述无齐次随机短核，纵使单步各日期结果一致。若每行长核可能偏差均不超过 \(\eta\)，在 \(\eta<1/4\) 时仍拒绝，\(\eta=1/4\) 正好可能相容。完整两位状态本身继续满足齐次组合。结果区分了「遗漏历史」与「时间律真的变了」这两待比较解释。

可执行的普通对照用真实二元核设置两方向单步翻转率皆为 \(1/4\)，两步翻转率皆应为 \(3/8\)。若装置允许独立读出两个当前寄存器，可用读全状态与只读第一位的办法核验哪种状态声明通过。有限时段的通过只约束这些范围。

## 复算

将以下保存为 `HorizonAcceptance.lean`、`HorizonAudit.lean` 和 `verify_temporal_composition.py`。Lean 4.19.0 核验二元根的存在条件、拒绝见证、边界和正常两步。Python 有理数复核平稳反例与精确容差，另外数值测试 45 组可行根。此包是数学结果，真实记录单独登记。

~~~bash
lake --no-cache build GCT.Causality.BinaryHorizonRoot
lake env lean --stdin -DwarningAsError=true < /path/to/HorizonAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/HorizonAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_temporal_composition.py
~~~

~~~lean
import GCT.Causality.BinaryHorizonRoot

open GCT.Causality.BinaryHorizonRoot

example :
    ¬ ∃ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
      twoTickFlip x y = 3 / 4 ∧ twoTickFlip y x = 3 / 4 := by
  rw [binary_square_root_iff _ _ (by norm_num) (by norm_num)]
  norm_num

example :
    ∃ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
      twoTickFlip x y = 1 ∧ twoTickFlip y x = 0 :=
  (binary_square_root_iff 1 0 (by norm_num) (by norm_num)).2 (by norm_num)

example : twoTickFlip (1 / 4) (1 / 4) = 3 / 8 := by
  norm_num [twoTickFlip]
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.BinaryHorizonRoot

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.BinaryHorizonRoot then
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
from itertools import product
from math import sqrt


states = tuple(product((0, 1), repeat=2))

def transition(before, after):
    x, y = before
    new_y, z = after
    return (F(3, 4) if z != x else F(1, 4)) if y == new_y else 0


assert all(sum(transition(t, u) for u in states) == 1 for t in states)
assert all(sum(transition(t, u) for t in states) == 1 for u in states)

def recorded_kernel(horizon):
    def walk(state, steps):
        if not steps:
            return (int(state[0] == 0), int(state[0] == 1))
        return tuple(sum(transition(state, nxt) * walk(nxt, steps - 1)[y] for nxt in states)
                     for y in (0, 1))
    return tuple(tuple(sum(F(1, 2) * walk((x, neighbor), horizon)[y] for neighbor in (0, 1))
                       for y in (0, 1)) for x in (0, 1))

short, long = recorded_kernel(1), recorded_kernel(2)
assert short == ((F(1, 2), F(1, 2)),) * 2
assert long == ((F(1, 4), F(3, 4)), (F(3, 4), F(1, 4)))
a, b = long[0][1], long[1][0]
assert 1 - a - b == F(-1, 2)
assert all(2 * (a - tolerance) > 1 for tolerance in (0, F(1, 8), F(3, 16)))
assert 2 * (a - F(1, 4)) == 1

one_flip = F(1, 4)
assert one_flip * (2 - 2 * one_flip) == F(3, 8)

admitted = 0
for x, y in product([F(i, 8) for i in range(9)], repeat=2):
    if x + y > 1:
        continue
    denominator = 1 + sqrt(1 - x - y)
    f, g = float(x) / denominator, float(y) / denominator
    assert 0 <= f <= 1 and 0 <= g <= 1
    assert abs(f * (2 - f - g) - x) < 1e-12
    assert abs(g * (2 - g - f) - y) < 1e-12
    admitted += 1
assert admitted == 45
print("Four-state stationary witness, tolerance 1/4, and 45 binary roots passed.")
~~~

新模块、三项独立测试、总导入及四项新声明的基础依赖检查均通过。下一项以真实物理时间戳数据复算同一起始记录的一步、两步计数。
