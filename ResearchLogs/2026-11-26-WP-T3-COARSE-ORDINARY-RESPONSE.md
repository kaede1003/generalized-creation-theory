# 目标 3 · 粗普通记录下可检验的同层响应

从 `91ea67d` 接续。T147 的同一普通记录检验要求其记录已覆盖允许的通道。实际档案有时只存粗分记录 \(C=g(T)\)，而装置仍能读到细记录 \(T\)。本包在细分分布和响应变化均有独立上界时，为同层解释给出精确容差。[完整记录的共同响应](2026-11-26-WP-T3-COMMON-TRANSCRIPT-RESPONSE.md)

## 同一粗格内的充要范围

固定分配前背景及一个普通粗格 \(c\)。两路线的正常细记录条件分布为 \(\mu_z^c\)，有独立总变差上界 \(\delta_c\)。正常装置共用细响应 \(q(t)\)，已校准在 \([\ell_c,u_c]\subseteq[0,1]\) 内，且同粗格任意两细值的响应差至多 \(\omega_c\)。设 \(w_c=\min(\omega_c,u_c-\ell_c)\)、\(\gamma_c=\delta_c w_c\)。粗条件输出率精确满足
\[
 r_z(c)\in[\ell_c,u_c],\qquad
 |r_1(c)-r_0(c)|\le\gamma_c
\]
的含义是：当粗格至少有两个独立可选细值，且给定的只是上述约束，每个在右侧可行的两率都能由一个共同细响应实现。

必要性是有界响应期望差不超过总变差乘响应宽度。Lean 以将非零宽度归一化到 \([0,1]\) 的方式核验。零幅时条件率恒定。充分性取 \([\ell_c,u_c]\) 内长度为 \(w_c\)、能容纳两率的区间 \([a,a+w_c]\)。两率跨度至多 \(w_c\)，所以能选到这样的区间。用两细态的共同响应分别为两端，令两路线落上端的概率为 \((r_z-a)/w_c\)，则细记录总变差是两率差除以宽度，并满足 \(\delta_c\)。若宽度为零直接取常数。若粗格仅有一个细值，就需要正常两率相同。某组没有进入此粗格，只要求有记录的一组率在范围内。

## 整体预算和例外

若粗格概率为 \(a_z(c)\)，在已知第一路粗条件率时，另一路整体率的两端是将各粗格的 \([r_0-\gamma_c,r_0+\gamma_c]\) 截到 \([\ell_c,u_c]\) 后按 \(a_1(c)\) 加权。只有整体第一路率时，把该加权等式及同格线性约束一起检验。若两臂各率都自由，整体单向输出差最大值为
\[
 \sum_c \left[(a_1-a_0)_+u_c+\min(0,a_1-a_0)\ell_c+\min(a_0,a_1)\gamma_c\right].
\]
固定每格，当 \(a_1\ge a_0\)，取 \(r_1=u_c,r_0=u_c-\gamma_c\) 达界；当 \(a_1<a_0\)，取 \(r_0=\ell_c,r_1=\ell_c+\gamma_c\) 达界。取两方向较大值是绝对差界。若知道跨格共享的额外响应参数，则相应联立，可以更紧。

两路各有例外预算时，可像 T147 从观察联合格中选正常质量。令正常粗总量、成功量为 \(m_z(c),b_z(c)\)。对正常全体保留各臂预算，逐格要求 \(\ell_c m_z\le b_z\le u_cm_z\) 及
\[
 |b_1m_0-b_0m_1|\le\gamma_c m_0m_1.
\]
这作为联合区间的多项式可行性检验。正常率的区间与总变差需校准于正常细分，而非未经处理的全体记录。零质量臂不提供相除约束。

## 从粗分误判到可检验实验

同一粗标签常量，细记录为一位。两路该细位为 1 的概率分别为 \(1/4,3/4\)，装置共用细输出率 \(q(0)=1/4,q(1)=3/4\)。粗读出率便是 \(3/8,5/8\)。不核验细态时，看粗常量会以零容差拒绝。已有细分总变差上界和响应宽度均为 \(1/2\) 时，这个 \(1/4\) 的差恰好在容许边界。

实际可以分开校准两项量。第一组试验记录各路线实际收到的所有登记细值及失败，保持同一粗格并给条件细律同时误差区间。第二组把允许的细值逐个独立随机回放到同一被测背景，保持粗值并让接收端读不到附带分组信息，随后用独立通道记录输出。这个方案直接估计细律差与响应幅度。未登记值及无法完成写入的质量要独立定界，不能用同一次粗输出差反推两项上界。数学判据排除的是已独立限定的普通通道类。

## 可复验检查

把代码块存为 `CoarseResponseAcceptance.lean`、`CoarseResponseAudit.lean` 和 `verify_coarse_response.py`。用 Lean 4.19.0。Python 用有理数核验 29 个两细态实现、粗分反例及两粗格整体上界。这些为数学和合成检验。

~~~bash
lake --no-cache build GCT.Causality.TranscriptResponseRange
lake env lean --stdin -DwarningAsError=true < /path/to/CoarseResponseAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/CoarseResponseAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_coarse_response.py
~~~

~~~lean
import GCT.Causality.TranscriptResponseRange

open GCT.Entropy GCT.Causality.TranscriptResponseRange

example {Record : Type*} {records : Finset Record} (a b : Distribution records)
    (response : Record → ℝ)
    (range : ∀ t ∈ records, response t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    |expectation b response - expectation a response| ≤ (1 / 2) * totalVariation a b := by
  calc
    _ ≤ ((3 / 4 : ℝ) - 1 / 4) * totalVariation a b :=
      abs_rate_gap_le_response_width a b response (1 / 4) (3 / 4) (by norm_num) range
    _ = _ := by ring

example {Record : Type*} {records : Finset Record} (a b : Distribution records)
    (response : Record → ℝ)
    (range : ∀ t ∈ records, response t ∈ Set.Icc (0 : ℝ) 1) :
    |expectation b response - expectation a response| ≤ totalVariation a b := by
  simpa using abs_rate_gap_le_response_width a b response 0 1 zero_lt_one range
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.TranscriptResponseRange

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.TranscriptResponseRange then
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


def response_bounds(lower, upper, variation, transcript_tv):
    return min(upper - lower, variation) * transcript_tv


lo, hi, oscillation, distance = F(1, 8), F(7, 8), F(1, 2), F(1, 2)
width = min(hi - lo, oscillation)
slack = response_bounds(lo, hi, oscillation, distance)
count = 0
for first, second in product((F(i, 8) for i in range(1, 8)), repeat=2):
    if abs(first - second) > slack:
        continue
    low = max(lo, max(first, second) - width)
    assert low <= min(first, second, hi - width)
    a, b = (first - low) / width, (second - low) / width
    assert 0 <= a <= 1 and 0 <= b <= 1
    assert abs(a - b) <= distance
    assert (low + a * width, low + b * width) == (first, second)
    count += 1
assert count == 29

ordinary = (F(1, 4), F(3, 4))
route_weights = (F(1, 4), F(3, 4))
observed = tuple(ordinary[0] * (1 - weight) + ordinary[1] * weight for weight in route_weights)
assert observed == (F(3, 8), F(5, 8))
assert observed[1] - observed[0] == response_bounds(F(1, 4), F(3, 4), F(1, 2), F(1, 2))

def maximum_gap(a0, a1, low, high, gamma):
    return sum((p1 - p0) * (u if p1 >= p0 else l) + min(p0, p1) * g
               for p0, p1, l, u, g in zip(a0, a1, low, high, gamma))

a0, a1 = [F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]
lo, hi, gamma = [F(1, 4), F(1, 4)], [F(3, 4), F(3, 4)], [F(1, 8), F(1, 4)]
grid = tuple(F(i, 8) for i in range(2, 7))
pairs = [tuple((r0, r1) for r0, r1 in product(grid, repeat=2) if abs(r1 - r0) <= g) for g in gamma]
assert maximum_gap(a0, a1, lo, hi, gamma) == max(
    sum(w1 * r1 - w0 * r0 for w0, w1, (r0, r1) in zip(a0, a1, candidate))
    for candidate in product(*pairs)
)
print("29 exact fine-state lifts, coarse failure and two-fiber rate budget verified.")
~~~

新模块、两项独立输入、总导入和新声明基础依赖检查均通过。
