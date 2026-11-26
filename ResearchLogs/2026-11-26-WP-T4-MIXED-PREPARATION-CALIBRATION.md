# 目标 4 · 初态制备和读出均不精确时的可行性

从 `e40056f` 接续。纯初态的两时限逆解已经给出。真实装置常有初态制备误差，读出也只能独立校准到联合区间。本包把两类不确定性共同纳入齐次时间组合检验。[已知初态的逆解](2026-11-26-WP-T4-SHARED-READOUT.md) · [双位置资料](2026-11-26-WP-T4-DUAL-POSITION-CALIBRATION.md)

## 固定一项标量后的完整线性约束

两预设制备组 \(i=0,1\) 的实际初态为 1 的概率记 \(\rho_i\)，在所测时限之间按同一独立方案制备。它们可以是已知混合，也可属于独立校准的非空联合多面体 \(H\rho\le b,0\le\rho\le1\)。同一非扰动终点读出的两条件率 \((e_0,e_1)\) 有其自己的联合多面体。两套校准给的是两参数对各自的限制；已知跨套共同约束还需另行保留。以下先按读出方向 \(e_1\ge e_0\)。反向可翻转报告标签并相应转换输出、校准约束，再用同一检验。未知方向须保留两分支。

真实一步翻转率为 \(x,y\)，设 \(\lambda=1-x-y\in[-1,1]\)。置
\[
\alpha=e_0,\quad \kappa=e_1-e_0,\quad \eta=\kappa x,\quad z_i=\kappa\rho_i.
\]
两时限各组报告率为
\[
 v_{1,i}=\alpha+\eta+\lambda z_i,\qquad
 v_{2,i}=\alpha+(1+\lambda)\eta+\lambda^2 z_i.
\]
公式由二元实际状态概率的一步更新 \(p\mapsto x+\lambda p\) 得到。Lean 核验两式的精确仿射形式。给定 \(\lambda\)，下列条件均是线性的。

- \(\alpha,\kappa\ge0\)，\(\alpha+\kappa\le1\)，读出联合校准施于 \((\alpha,\alpha+\kappa)\)。
- \(\kappa\max(0,-\lambda)\le\eta\le\kappa\min(1,1-\lambda)\)，保证真实翻转可取在单位区间内。
- \(0\le z_i\le\kappa\)，\(Hz\le b\kappa\)，保留制备校准的联合约束。
- 上面两个报告率公式落在同时有效的观测可行域，两时限采用同一个核和读出。

若 \(\kappa>0\)，由可行解反解 \(x=\eta/\kappa\)、\(y=1-\lambda-x\)、\(\rho_i=z_i/\kappa\)，反之各项由模型直接推出。若 \(\kappa=0\)，\(z_i,\eta\) 都为 0，四率均等于 \(\alpha\)。此时制备校准因非空可任取，短核从给定 \(\lambda\) 的合法翻转区间任选。故这是对指定 \(\lambda\) 的精确充要检验。

## 如何确定全体可行的衰减

精确记录的行差满足
\[
 d_1=(\rho_1-\rho_0)\kappa\lambda,\qquad
 d_2=(\rho_1-\rho_0)\kappa\lambda^2 .
\]
非零 \(d_1\) 直接确定 \(\lambda=d_2/d_1\)，即使两个制备率均未知。先检查 \(\lambda\in[-1,1]\)，再做一次线性可行性检验。若校准保证 \(0\le(\rho_1-\rho_0)\kappa\le M\)，必要界为 \(0\le d_2\le|d_1|\)、\(d_1^2\le M d_2\)。这些比较不经不稳定的逐格相除。\(d_1=0,d_2\ne0\) 时模型不相容。行差皆零时，两制备可能根本没有区分度。两时限内各组都相同而时限之间仍可变化。例如两组均确切初始为 0、精确读出、\(x=y=1/4\)，则两时限分别都为 \(1/4\) 和 \(3/8\)。若制备区分度有严格正的独立下界，同期零行差则迫使读出对状态无区分度或一步核两行相同，四率须相同。

区间观测时保留一个 \(\lambda\in[-1,1]\) 的标量搜索及每点的线性约束，有限网格通过只证明被试点可行，不能用于证明整段不可行。若校准用有理数表示，有一个精确决策途径。把 \(\lambda\) 按正负分段，使所有矩阵系数都是多项式；候选可行集有界，非空即有顶点。枚举活跃约束的满秩基，克莱姆法则把候选解及每条剩余约束写成关于 \(\lambda\) 的有理函数。对分母和分子做实根隔离，检查各根点及符号不变的开区间。这里证明有限判定化简，复算运行的是精确率下固定衰减的例子，未实现整段实根隔离器。

## 两步通过后仍留第三步

令当前完整状态含一个输出位和两个轮替的翻转位。初始两个翻转位独立且各为 Bernoulli \(1/4\)，每步用其中一位翻转输出，再交换这两个翻转位。若输出位初始均匀且独立，完整三位过程平稳。对两个已核验输出初态，第一与第二步翻转率恰同于 \(x=y=1/4\) 的齐次二元核，分别为 \(1/4,3/8\)。第三步里第一翻转位作用两次抵消，真实翻转率回到 \(1/4\)，而该二元核预测 \(7/16\)。使用同一个 \((1/8,7/8)\) 的读出，初始 0 的第三时限报告率分别为 \(5/16\) 与 \(29/64\)。因此继续校准并独立测第三步能区分这两种机制。二步是否通过只是对已测试时限的结论。

## 复验

把以下保存为 `MixedReadoutAcceptance.lean`、`ReadoutAudit.lean` 与 `verify_mixed_horizon_calibration.py`。Lean 4.19.0 核验固定衰减的两项仿射形式及新测试。Python 用有理数构造观测率与第三步反例，在 SciPy 1.17.0 下验证两个固定衰减线性约束的相容与拒绝。已独立校准的起始制备和两终点条件率仍是现实实验前提。

~~~bash
lake --no-cache build GCT.Causality.BinaryHorizonReadout
lake env lean --stdin -DwarningAsError=true < /path/to/MixedReadoutAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/ReadoutAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_mixed_horizon_calibration.py
~~~

~~~lean
import GCT.Causality.BinaryHorizonReadout

open GCT.Causality.BinaryHorizonReadout

example :
    readoutAfterTick (1 / 8)
      (readoutAfterTick (1 / 4) (1 / 8) (1 / 8 + 3 / 4))
      (readoutAfterTick (1 / 8) (1 / 8 + 3 / 4) (1 / 8)) = 95 / 256 := by
  calc
    _ = 1 / 8 + (3 / 4) * (1 / 4) + (1 - 1 / 4 - 1 / 8) * ((3 / 4) * (1 / 8)) :=
      (mixed_preparation_two_horizon_forms (1 / 4) (1 / 8) (1 / 8) (3 / 4) (1 / 8)).1
    _ = _ := by norm_num

example (x y a rho : ℝ) :
    readoutAfterTick rho
      (readoutAfterTick x (readoutAfterTick x a (a + 0)) (readoutAfterTick y (a + 0) a))
      (readoutAfterTick y (readoutAfterTick y (a + 0) a) (readoutAfterTick x a (a + 0))) =
      a := by
  calc
    _ = a + (1 + (1 - x - y)) * (0 * x) + (1 - x - y) ^ 2 * (0 * rho) :=
      (mixed_preparation_two_horizon_forms x y a 0 rho).2
    _ = _ := by simp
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

from scipy.optimize import linprog


def fit_at_decay(decay, reported, detector=(), preparation=()):
    """Exact reported means, oriented detector, fixed decay; use a numerical LP for replay."""
    inner_x, outer_x = max(0, -decay), min(1, 1 - decay)
    # Columns are detector intercept, detector contrast, contrast * x, and two scaled starts.
    upper = [
        (1, 1, 0, 0, 0),
        (0, -outer_x, 1, 0, 0),
        (0, inner_x, -1, 0, 0),
        (0, -1, 0, 1, 0),
        (0, -1, 0, 0, 1),
    ]
    limits = [1, 0, 0, 0, 0]
    for a, b, limit in detector:
        upper.append((a + b, b, 0, 0, 0))
        limits.append(limit)
    for a, b, limit in preparation:
        upper.append((0, -limit, 0, a, b))
        limits.append(0)
    equality = [
        (1, 0, 1, decay, 0),
        (1, 0, 1, 0, decay),
        (1, 0, 1 + decay, decay**2, 0),
        (1, 0, 1 + decay, 0, decay**2),
    ]
    return linprog([0] * 5, A_ub=upper, b_ub=limits, A_eq=equality, b_eq=reported, method="highs")


def rates(decay, intercept, contrast, flip, starts):
    shift = contrast * flip
    z = [contrast * value for value in starts]
    return tuple([intercept + shift + decay * v for v in z] +
                 [intercept + (1 + decay) * shift + decay**2 * v for v in z])


decay, intercept, contrast, x = F(5, 8), F(1, 8), F(3, 4), F(1, 4)
reported = rates(decay, intercept, contrast, x, (F(1, 8), F(3, 4)))
contrast1 = reported[1] - reported[0]
contrast2 = reported[3] - reported[2]
assert contrast1 and contrast2 / contrast1 == decay
assert contrast1**2 / contrast2 == F(15, 32)
sum_detector_one = [(1, 1, 1), (-1, -1, -1)]
ordered_start = [(1, -1, F(-1, 2))]
assert fit_at_decay(decay, reported, sum_detector_one, ordered_start).success
# The required product of start separation and readout contrast is larger than 2/5.
assert fit_at_decay(decay, reported, sum_detector_one, [(-1, 1, F(2, 5))]).status == 2
print("Mixed preparation exact observed rates:", reported, "; decay:", decay)

degenerate = (F(1, 4), F(1, 4), F(3, 8), F(3, 8))
assert fit_at_decay(F(1, 2), degenerate).success
assert fit_at_decay(F(1, 2), degenerate, preparation=ordered_start).status == 2

def periodic_noise_flip_prob(horizon):
    ans = F(0)
    for first, second in product((0, 1), repeat=2):
        bits = (first, second)
        weight = (F(1, 4) if first else F(3, 4)) * (F(1, 4) if second else F(3, 4))
        if sum(bits[t % 2] for t in range(horizon)) % 2:
            ans += weight
    return ans

detector = lambda flip: F(1, 8) + F(3, 4) * flip
for horizon in (1, 2):
    assert detector(periodic_noise_flip_prob(horizon)) == detector((1 - F(1, 2)**horizon) / 2)
assert detector(periodic_noise_flip_prob(3)) == F(5, 16)
assert detector((1 - F(1, 2)**3) / 2) == F(29, 64)
print("Mixed-start degeneracy and exact third-horizon hidden-memory witness passed.")
~~~

下一个经验条件是同一实际命令的至少三个独立时限、已审计的初态和每个时限使用同一已校准的终点检测。尚不具备时优先核查完整态观测是否会改变可辨识性。

更新后的模块、两项新输入、总导入及该模块三项声明的基础依赖检查均通过。
