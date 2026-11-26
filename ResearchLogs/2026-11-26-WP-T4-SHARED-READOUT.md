# 目标 4 · 共用误分类通道时的一步与两步

从 `5b195a4` 接续。真实的二元状态若由同一个时间规则转移，观测到的标签仍可能出错。本包给出在初态独立核验、终点读出通道共用时，怎样从准确率表分离真实转移与误分类。[二元真实核的组合](2026-11-26-WP-T4-TEMPORAL-KERNEL-COMPOSITION.md)

## 精确数据的联合可行性

分别验证实际起始状态 \(0,1\)。同一真实二元短核 \(K\) 两方向翻转率为 \(x,y\)。读出条件率 \(e_i=P(\text{报告 }1\mid\text{实际末态 }i)\) 在两个时限共用，不改变真实演化。独立校准给出完整允许区域 \(C\subseteq[0,1]^2\)；仅知道逐行区间时可用该矩形。令两时限按实际起始状态分组的报告率向量为 \(v_1,v_2\)。模型给出
\[
v_1=Ke,\qquad v_2=K^2e=Kv_1.
\]
记 \(d_n=v_{n,1}-v_{n,0}\)，\(\kappa=e_1-e_0\)、\(\lambda=1-x-y\)。因为一步二元核使行差乘以 \(\lambda\)，有 \(d_1=\kappa\lambda,d_2=\kappa\lambda^2\)，所以
\[
d_1^2=\kappa d_2.
\]
Lean 核验这个不经除法的必要恒等式。已校准 \(0<\kappa\le1\) 时还必有 \(d_1^2\le d_2\le|d_1|\)。

当 \(d_1\ne0\) 时，\(v_2=Kv_1\) 迫使
\[
x=(v_{2,0}-v_{1,0})/d_1,\qquad
y=(v_{1,1}-v_{2,1})/d_1.
\]
若两数均为概率且 \(d_2\ne0\)，唯一候选通道为 \(\kappa=d_1^2/d_2\)、\(e_0=v_{1,0}-\kappa x\)、\(e_1=e_0+\kappa\)。检验它属于 \(C\) 即为精确充要条件。充分性是先由上述 \(x,y\) 得 \(Kv_1=v_2\)，且该核的 \(\lambda=d_2/d_1\)，再由候选 \(e\) 的第 0 行和行差验证 \(Ke=v_1\)。当 \(d_1=0\)，四个报告率必须等于同一个值 \(t\)，且 \(C\) 中存在两端能夹住 \(t\) 的通道。构造两行相同的短核，令两行按相同比例混合通道的两行即可。已独立校准且可逆的混合制备矩阵可以先从两时限各自的向量中解出纯初态率，再用同一判据。

## 三个可区分的精确例子

取 \(x=y=1/4\)，稳定通道 \(e=(1/8,7/8)\) 产生
\[
v_1=(5,11)/16,\qquad v_2=(13,19)/32.
\]
若直接把带误分类的一步观察表平方，其第一行给 \(55/128\)，实有 \(52/128\)。共同误分类校正后完全相容。

保持同一个真实核，但只令第二时限使用 \((1/4,3/4)\) 的读取通道，则 \(v_2=(7,9)/16\)。共用通道公式要求 \(\kappa=9/8\)，物理上不可能。这说明时限不同的检测表现也能造成拒绝。只有另独立校准检测及状态制备，才可把拒绝指向已声明输入遗漏历史或规则差异。

再取独立校准的边缘区间 \(e_0\in[1/8,1/4], e_1\in[3/4,7/8]\)，同时校准得到 \(e_0+e_1=1\)。若实际唯一候选 \((1/8,3/4)\)，两个边缘都落在区间内，但联合条件失败。故校准应保有联合约束。

## 复验与下一项

把三个块依次存为 `ReadoutAcceptance.lean`、`ReadoutAudit.lean`、`verify_readout_horizons.py`，用仓库固定 Lean 4.19.0。数学日志的唯一解、退化情形及物理条件有独立证明。代码用有理数检查 625 种转移和通道配置，其中 400 个非退化，另外复验三种见证。

~~~bash
lake --no-cache build GCT.Causality.BinaryHorizonReadout
lake env lean --stdin -DwarningAsError=true < /path/to/ReadoutAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/ReadoutAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_readout_horizons.py
~~~

~~~lean
import GCT.Causality.BinaryHorizonReadout

open GCT.Causality.BinaryHorizonReadout

example : ((3 / 8 : ℝ)) ^ 2 = (3 / 4) * (3 / 16) := by
  have h := first_contrast_sq_eq_detector_mul_second_contrast (1 / 4) (1 / 4) (1 / 8) (7 / 8)
  convert h using 1 <;> norm_num [readoutAfterTick]

example (x y z w : ℝ)
    (h : readoutAfterTick y w z = readoutAfterTick x z w) :
    readoutAfterTick y (readoutAfterTick y w z) (readoutAfterTick x z w) =
      readoutAfterTick x (readoutAfterTick x z w) (readoutAfterTick y w z) := by
  rw [h]
  unfold readoutAfterTick
  ring
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.BinaryHorizonReadout

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.BinaryHorizonReadout then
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


def apply(x, y, vector):
    a, b = vector
    return a + x * (b - a), b - y * (b - a)


def recover(first, second):
    d1, d2 = first[1] - first[0], second[1] - second[0]
    if d1 == 0 or d2 == 0:
        raise ValueError("Nonzero contrast needed for unique recovery.")
    x, y = (second[0] - first[0]) / d1, (first[1] - second[1]) / d1
    contrast = d1 * d1 / d2
    e0 = first[0] - contrast * x
    return x, y, (e0, e0 + contrast)


grid = [F(i, 4) for i in range(5)]
nondegenerate = 0
for x, y, e0, e1 in product(grid, repeat=4):
    first = apply(x, y, (e0, e1))
    second = apply(x, y, first)
    d1, d2 = first[1] - first[0], second[1] - second[0]
    assert d1**2 == (e1 - e0) * d2
    if d1:
        assert recover(first, second) == (x, y, (e0, e1))
        nondegenerate += 1
    else:
        assert first == second and first[0] == first[1]

x = y = F(1, 4)
stable = (F(1, 8), F(7, 8))
first = apply(x, y, stable)
second = apply(x, y, first)
assert first == (F(5, 16), F(11, 16)) and second == (F(13, 32), F(19, 32))
assert apply(first[0], 1 - first[1], first)[0] == F(55, 128) != second[0]

changing_detector = (F(1, 4), F(3, 4))
after_drift = apply(x, y, apply(x, y, changing_detector))
assert after_drift == (F(7, 16), F(9, 16))
invalid = recover(first, after_drift)[2]
assert invalid[1] - invalid[0] == F(9, 8) and min(invalid) < 0

joint_detector = (F(1, 8), F(3, 4))
j1 = apply(x, y, joint_detector)
j2 = apply(x, y, j1)
a, b = recover(j1, j2)[2]
assert F(1, 8) <= a <= F(1, 4) and F(3, 4) <= b <= F(7, 8) and a + b != 1
print("625 response combinations checked; identified nondegenerate rows:", nondegenerate)
print("Stable correction, detector drift, and joint calibration rejection passed.")
~~~

新模块、两项独立 Lean 输入及两项新声明的基础依赖检查均通过。下一经验核验将分别从真实时限估算误报率与灵敏度。之后处理采集误差和初态制备不精确时的联合可行性。
