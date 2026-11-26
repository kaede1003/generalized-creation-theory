# 目标 3 · 普通路径的条件输出能否共用

从 `763c3ef` 接续。已有完整普通记录概率盒的最紧总变差界。当每臂还记录了同试次的后续输出时，可以要求普通路径的响应在相同记录上相容。以下给出带独立例外的精确检验，及更快的局部排除规则。[普通记录的总体差界](2026-11-26-WP-T3-TRANSCRIPT-INTERVALS.md)

## 共同响应的精确判据

固定真实分配前背景。把正常试次上所有允许进入输出的普通路径记录为 \(t\)，核验正常试次的条件输出只使用这个接口。后续事件 \(y\in\{0,1\}\)。两臂有同时可用的联合格区间 \(p_z(t,y)\in[\ell_z(t,y),u_z(t,y)]\)，其中全体分配概率仍归一。普通模型可把每臂总质量至多 \(e_z\) 作为独立校准的例外，不约束例外输出。

与这些信息相容，当且仅当可选归一的联合表 \(p_z\) 及正常质量子表 \(0\le c_z(t,y)\le p_z(t,y)\)，正常总质量至少 \(1-e_z\)，并对每个普通记录满足
\[
 c_0(t,1)c_1(t,0)=c_1(t,1)c_0(t,0).
\]
正常质量的同一响应率 \(q_t\) 若存在，该等式直接成立。反过来任一臂在此格有正总质量时，用其成功率。两边有正质量时，上式迫使另一边同率。一边无质量时只用另一边，双零可任选。于是选择的子表和剩余例外表能实现全部允许记录。Lean 已形式化单格的等价性。这个精确条件是有限多项式可行性。对一般未知正常质量，它不自动是线性的或凸的。

例如两种全正常模型分别令某个记录的共同率为 0、1。第一种两臂该记录质量为 \(1/4,3/4\)，第二种换成 \(3/4,1/4\)，其余记录共同输出 0。两种模型分别可行。若把它们按等权合并且丢掉可区分的背景，该记录下两臂率反而成为 \(3/4,1/4\)。这说明不得把未校准背景合并当作共同响应的证明。

若独立监测还给出每臂每条记录的正常总质量 \(m_z(t)\)，可以设正常成功量 \(m_z(t)q_t\)、失败量 \(m_z(t)(1-q_t)\)。加上非负例外格得到 \(p_z\)，再约束区间及总质量。这时约束全是线性的。只有给了相应实际校准，才固定这些正常份额。

## 快速局部证书和严格增益

记全体记录质量为 \(a_z(t)\)、该格成功率为 \(r_z(t)\)，令 \(w_t=\min(a_0(t),a_1(t))\)。没有共同质量的格不贡献。若该格例外占比 \(\lambda_z\)，有 \(r_z=(1-\lambda_z)q_t+\lambda_z v_z\)，故
\[
 |r_1-r_0|\le\max(\lambda_0,\lambda_1),qquad
 \sum_t w_t|r_1-r_0|\le e_0+e_1.
\]
第一式的任一方向最大值至多为对应两例外率的凸组合。第二式用 \(w_t\lambda_z\le a_z\lambda_z\) 后相加。局部绝对差不会被不同记录上的反号变化抵消。用观测区间可以计算这个统计量的保守下界，也可在某格直接检验共同 \(q_t\) 的允许区间是否相交。局部证书是必要界，完整可行性仍用上面联合条件。

见证为普通机器记录 \(t=0,1\)。第一臂 \(P(t=1)=1/4,Y=t\)，第二臂 \(P(t=1)=1/2,Y=1-t\)。总体输出率差和记录总变差都为 \(1/4\)，旧全局检验以等号通过。两个记录内率完全相反，局部加权差为 \(3/4\)。至少一臂有至少 \(1/2\) 的例外，因为 \(t=0\) 的两臂质量为 \(3/4,1/2\)，正常率若共用则不能保留两边相反的确定性输出。令两个正常响应都为 0，删去第二臂 \(t=0\) 和第一臂 \(t=1\)，达到 \(1/2\) 的最小共同上界。

即使四格各有 \(\pm1/100\) 的同步误差窗且两臂各可有 \(1/10\) 例外，\(t=0\) 仍会拒绝。第一臂正常份额至少 \(0.64\)，成功量至多 \(0.01\)，要求 \(q_0\le1/64\)。第二臂正常份额至少 \(0.39\)，失败至多 \(0.01\)，要求 \(q_0\ge38/39\)。这两个区间不相交。若同层正常接口的条件差另有已校准 \(\eta_t\)，点态界可放宽为 \(\eta_t+(1-\eta_t)\max(\lambda_0,\lambda_1)\)。须逐格核验，不能将未测路径塞入任意容差后宣称排除。

## 复验与经验范围

把下面代码分别保存为 `CommonReadoutAcceptance.lean`、`CommonReadoutAudit.lean`、`verify_common_readout.py`。使用 Lean 4.19.0。Python 用有理数检验总体、局部、区间和例外见证，再用 SciPy 1.17.0 核对已知正常质量的线性相容与拒绝。没有找到满足完整普通接口、后续输出及独立例外监测的本轮实际试验，以上均为数学判据。后续优先找能保留同试次的实际路径记录、标记失败和独立后续读出的新对照。

~~~bash
lake --no-cache build GCT.Causality.CleanTranscriptResponse
lake env lean --stdin -DwarningAsError=true < /path/to/CommonReadoutAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/CommonReadoutAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_common_readout.py
~~~

~~~lean
import GCT.Causality.CleanTranscriptResponse

open GCT.Causality.CleanTranscriptResponse

example : ¬ ∃ q ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) = (3 / 4 + 0) * q ∧
    (1 / 2 : ℝ) = (0 + 1 / 2) * q := by
  rw [common_clean_response_iff _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : ∃ q ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) = (0 + 0) * q ∧
    (1 / 4 : ℝ) = (1 / 4 + 1 / 4) * q :=
  (common_clean_response_iff _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 (by norm_num)
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.CleanTranscriptResponse

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.CleanTranscriptResponse then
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

from scipy.optimize import linprog


first = [(F(3, 4), 0), (0, F(1, 4))]
second = [(0, F(1, 2)), (F(1, 2), 0)]
laws = (first, second)
tv = sum(abs(sum(a) - sum(b)) for a, b in zip(first, second)) / 2
gap = sum(b[1] - a[1] for a, b in zip(first, second))
local = sum(min(sum(a), sum(b)) * abs(a[1] / sum(a) - b[1] / sum(b))
            for a, b in zip(first, second))
assert tv == gap == F(1, 4) and local == F(3, 4)

# These cells are deterministic, so an interior response discards both arms.
best_cap = min(max(sum(sum(arm[t]) - arm[t][q] for t, q in enumerate(response))
                   for arm in laws)
               for response in product((0, 1), repeat=2))
assert best_cap == F(1, 2)

# Outer confidence bands with radius 1/100 and cap 1/10 per arm.
max_q_first = F(1, 100) / (F(3, 4) - F(1, 100) - F(1, 10))
min_q_second = 1 - F(1, 100) / (F(1, 2) - F(1, 100) - F(1, 10))
assert max_q_first == F(1, 64) < F(38, 39) == min_q_second


def fits_known_clean_mass(tables, clean_mass):
    constraints, limits = [], []
    for arm, masses in zip(tables, clean_mass):
        for i, ((zero, one), mass) in enumerate(zip(arm, masses)):
            # Here table cells are exact, so both clean cells must fit below them.
            row = [0] * len(masses)
            row[i] = mass
            constraints.extend((row, [-x for x in row]))
            limits.extend((one, zero - mass))
    return linprog([0] * len(clean_mass[0]), A_ub=constraints, b_ub=limits,
                   bounds=(0, 1), method="highs").success


assert fits_known_clean_mass(laws, [(F(3, 4), 0), (0, F(1, 2))])
assert not fits_known_clean_mass(laws, [(F(1, 2), F(1, 4)), (F(1, 10), F(1, 2))])
print("Global pass, local contradiction, independent caps and known-clean LP verified.")
~~~

新模块、两项独立 Lean 输入、总导入和两项新声明的基础依赖检查均通过。
