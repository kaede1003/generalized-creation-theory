# 目标 3 · 随机中介历史的最坏联结界

从 `cdbf14c` 接续。前一包用实际历史偏差和响应斜率界定两写入路线的容差。现实的随机分配通常每个试次只执行一条路线，分别观察到两组实际历史的分布。下一项是求在配对未知时，共同历史响应机制对两组输出率差能作出什么预测。[同一试次历史容差](2026-11-26-WP-T3-MEDIATOR-HISTORY.md)

## 假设和最紧容差

给定有限的历史空间 \(H\) 与距离 \(d\)，两个随机分配组的实际历史边缘为 \(P_0,P_1\)。同一潜在类型 \(t\) 在两个请求下可经历 \(h_0,h_1\)。在无旁路类型上，条件事件概率为 \(q_t(h_z)\)。函数 \(q_t:H\to[0,1]\) 与请求无关，各类型可不同，并在预先规定的度量上有共同 Lipschitz 上界 \(L\ge0\)。随机分配需独立于潜在类型。允许历史与类型相关。预计量的事件率是边缘期望。

任意历史联结记为 \(\gamma_{ij}\)。单个干净类型的条件概率差至多
\[
c_{ij}=\min\{1,Ld(i,j)\}.
\]
若独立监测只给出任一臂失败或旁路的共同例外质量上界 \(e\)，将联结分为干净质量 \(g_{ij}\) 和例外质量 \(b_{ij}\)。则历史边缘对输出率绝对差的最紧限制是
\[
B_e=\max_{g,b\ge0}
\left\{\sum_{i,j}(c_{ij}g_{ij}+b_{ij}):
         g+b\text{ 的行列边缘为 }P_0,P_1,\ \sum_{i,j}b_{ij}\le e\right\}.
\]
有限可行集非空且紧致。对每个干净类型用相应 \(c_{ij}\)，例外用概率差不超过 1，取期望即得必要性。Lean 核验这个固定联结上的必要界。对任意最优联结，在每对历史的干净质量上定义类型，令其共有响应 \(q_{ij}(h)=\min(1,Ld(i,h))\)，使两输出率分别为 \(0,c_{ij}\)。在例外组可取 \(0,1\)。总差达到 \(B_e\)。响应经补数可换符号。在只给两边历史边缘的条件下，这个投影界是锐的。

进一步，若已知两臂输出率 \(\mu_0,\mu_1\)，唯一额外限制是 \(|\mu_1-\mu_0|\le B_e\)。令差 \(\Delta\ge0\)，给每类成本 \(c\) 按比例取差 \(v=\Delta c/B_e\)，例外类型的成本取 1。可用基线 \(\mu_0(1-v)/(1-\Delta)\) 及其加 \(v\) 构造两条件概率。若 \(B_e=0\)，取同一常值响应即可。若 \(\Delta=1\)，用 \(0,1\) 两端。干净类型的两点概率差满足 Lipschitz 条件，可用两条上延伸的最小值并截到 1 来扩展。按联结加权后得到指定两率。

当 \(e=0\)，上式是成本的**最大**运输值。最小运输值只找到了历史边缘允许的最接近配对。若干净响应完全相同，或可核验每臂历史与响应类型独立，则可用单个响应的边缘积分差，进而用最小运输值上界。随机分配本身只平衡分配前潜在总体，实际写入成效可随类型变动。Callaway 的潜在结果论文说明为何随机实验可识别边缘而未识别个体联结。Peyré 与 Cuturi 的运输定义明确最小值选取一个可行联结。这里的最大值来自对未知真实联结给上界。[Callaway 论文，第 10 页式 (2.1)](https://raw.githubusercontent.com/bcallaway11/bcallaway11.github.io/d8ec37b4c48016ce99ca5f4109903e2f74cc55d6/files/DTE/dte1.pdf#page=10) · [Peyré 与 Cuturi，§2.3](https://raw.githubusercontent.com/optimaltransport/optimaltransport.github.io/2fa6db6e6a48ab9bd6676088db00bd7c5c8b4203/pdf/ComputationalOT.pdf#page=19)

## 两个反例

历史只有 \(0,1\)，距离为 1。两等概率类型分别经历 \(0\to1\) 与 \(1\to0\)。底层函数分别用 \(1/4+h/2\) 和 \(3/4-h/2\)。两臂历史边缘均均匀，最小运输成本为零，而 \(L=1/2\) 时纯中介的实际输出率差恰为 \(1/2\)。若令第一个类型对历史 1 的两臂概率分别为 \(1/4,3/4\)，第二个类型反向，则两臂历史条件于类型也具有随机性，输出率差仍有 \(1/4\)。

例外质量不能直接套用于已经平均的成本。令第一臂历史恒为 0，第二臂两个历史各占一半，仍用 \(L=1/2\)。无例外最大预算为 \(1/4\)。用 \(e=1/4\) 标记同历史的四分之一质量为例外，最紧预算升至 \(1/2\)。直接把均值 \(1/4\) 代入前包的均匀逐类型公式会得到 \(7/16\)。该公式的前提是每个干净类型成本由同一常数统一上界。这里每对代价不同。由独立物理校准限制例外可落入的历史格时，可以收紧本包的线性约束。

## 复验与证据边界

Lean 4.19.0 核验有限试次律的加权不等式，完整的最大运输锐性由上面构造给出。将以下块分别保存为 `HistoryAcceptance.lean`、`HistoryAudit.lean` 和 `verify_history_transport.py`。在仓库根目录运行。Python 使用 SciPy 1.17.0 核对四个小型运输预算及两个历史见证；这些是合成数据。

~~~bash
lake --no-cache build GCT.Causality.HistoryCouplingBudget
lake env lean --stdin -DwarningAsError=true < /path/to/HistoryAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/HistoryAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_history_transport.py
~~~

~~~lean
import GCT.Causality.HistoryCouplingBudget

open GCT.Entropy GCT.Causality.HistoryCouplingBudget

example {Trial : Type*} {trials : Finset Trial}
    (law : Distribution trials) (first second : Trial → ℝ)
    (firstRange : ∀ t ∈ trials, first t ∈ Set.Icc (0 : ℝ) 1)
    (secondRange : ∀ t ∈ trials, second t ∈ Set.Icc (0 : ℝ) 1)
    (agreement : ∀ t ∈ trials, first t = second t) :
    expectation law second = expectation law first := by
  have h := abs_rate_gap_le_history_budget law first second (fun _ => 0)
    (fun _ => False) firstRange secondRange (by
      intro t ht _
      simp [agreement t ht])
  simp [expectation] at h
  simpa only [expectation, sub_eq_zero] using h

example {Trial : Type*} {trials : Finset Trial}
    (law : Distribution trials) (first second : Trial → ℝ)
    (firstRange : ∀ t ∈ trials, first t ∈ Set.Icc (0 : ℝ) 1)
    (secondRange : ∀ t ∈ trials, second t ∈ Set.Icc (0 : ℝ) 1) :
    |expectation law second - expectation law first| ≤ 1 := by
  have h := abs_rate_gap_le_history_budget law first second (fun _ => 0)
    (fun _ => True) firstRange secondRange (by simp)
  simpa [expectation, law.normalized] using h
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.HistoryCouplingBudget

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.HistoryCouplingBudget then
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

import numpy as np
from scipy.optimize import linprog


def cost_budget(left, right, costs, exception):
    height, width = costs.shape
    pairs = height * width
    clean, dirty = range(pairs), range(pairs, 2 * pairs)
    row = np.zeros((height + width, 2 * pairs))
    for i in range(height):
        for j in range(width):
            k = i * width + j
            row[[i, height + j], k] = 1
            row[[i, height + j], pairs + k] = 1
    total_dirty = [int(k in dirty) for k in range(2 * pairs)]
    objective = [-costs.flat[k] for k in clean] + [-1] * pairs
    result = linprog(objective, A_eq=row, b_eq=[*left, *right],
                     A_ub=[total_dirty], b_ub=[exception], method="highs")
    assert result.success, result.message
    return -result.fun


costs = np.array([[0, 0.5], [0.5, 0]])
equal = [0.5, 0.5]
assert cost_budget(equal, equal, costs, 0) == 0.5
assert cost_budget(equal, equal, costs, 0.25) == 0.625
assert cost_budget([1, 0], equal, costs, 0) == 0.25
assert cost_budget([1, 0], equal, costs, 0.25) == 0.5

types = [(0, 1), (1, 0)]
for h0, h1 in types:
    response = lambda x: F(1, 4) + F(1, 2) * abs(x - h0)
    assert response(h1) - response(h0) == F(1, 2)
for arm in zip(*types):
    assert sorted(arm) == [0, 1]

# Two equally likely types have stochastic histories and opposing slopes.
# Conditional means of H for the plus type are 1/4 then 3/4, reversed for minus.
for sign, h0, h1 in [(1, F(1, 4), F(3, 4)), (-1, F(3, 4), F(1, 4))]:
    assert sign * F(1, 2) * (h1 - h0) == F(1, 4)
print("Equal histories: minimum cost 0, sharp maximum 1/2, stochastic gap 1/4.")
print("Known exception mass 1/4: uniform example 5/8, unequal example 1/2.")
~~~

公开资料仍须核对请求、实际历史、下游读出与例外的独立监测。本包的下一项使用每臂同试次的历史和输出联合格，检验这些已观测关联可否进一步收紧界。

新模块、两项独立 Lean 输入和总导入均通过，三项新声明的基础依赖均在白名单内。复核未重跑之前的工作包。
