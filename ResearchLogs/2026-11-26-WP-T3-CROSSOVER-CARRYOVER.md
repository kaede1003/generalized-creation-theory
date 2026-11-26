# 目标 3 · 随机顺序下的复位残留与首期对照

从 `b78e8f5` 接续。已经证明随机交叉顺序可以保留看似良好的配对，即使第二期资料受前次残留影响。本包解决第二期无法验证完全复位时，分开记录两个时期能推断哪种路线效果。[部分复位审计](2026-11-26-WP-T3-PARTIAL-RESET-PAIRING.md)

## 四个观察量与目标

在共同分配前总体内随机指定执行次序 \(01\) 或 \(10\)。两个次序在所用各背景内都有正概率。第一期从新鲜基线开始，路线 0、1 的均值分别为 \(f_0,f_1\)。第二期观察到路线 \(z\) 在另一条路线之后的均值 \(a_z\)。令 \(b_z\) 表示第二期若从新鲜基线直接走路线 \(z\) 的潜在均值。目标是新鲜基线平均差 \(\Delta_*=[(f_1-f_0)+(b_1-b_0)]/2\)。两个时期等权但可有不同效果，目标不会把单一期的结果外推到另一时期。第一期差 \(f_1-f_0\) 自身可由次序随机化识别。

观察平衡差 \(\Delta_{\rm obs}=[(f_1-f_0)+(a_1-a_0)]/2\) 等于标准化后平均两个次序的带符号同装置差。若两个次序入组比例不同，直接按路线把各时期读出合并会改变权重。以 \(p=P(01)\) 为例，直接合并相对平衡差会额外带入 \((p-1/2)(a_1+a_0-f_1-f_0)\)。按共同分配前总体分层后，先标准化四个时期和路线的条件均值，再使用事前固定时期权重。

## 校准残留的精确区间

若独立复位校准给出 \(|a_z-b_z|\le\epsilon_z\)，则
\[
 l_z=\max(0,a_z-\epsilon_z),\qquad u_z=\min(1,a_z+\epsilon_z)
\]
确定每臂新鲜均值区间。两个校准误差自由取值时，\(\Delta_*\) 的最紧区间为
\[
 \left[\frac{f_1-f_0+l_1-u_0}{2},\quad
       \frac{f_1-f_0+u_1-l_0}{2}\right].
\]
端点直接选取各臂的相反端，区间内值可通过混合达到。保持随机次序的完整已观测配对律，再加入给定边缘的未观测新鲜结果即可实现这些均值。若独立实验直接限制同单位实际第二期与新鲜第二期二值结果相反的比例，也可分别以 Bernoulli 的最大相等联结达到恰为均值差的相反率。该论证允许序列内任意相关，也保留了两序列已观察的关联。联合复位校准若另有限制，应加入额外约束。

不考虑概率截断时，\(|\Delta_{\rm obs}-\Delta_*|\le(\epsilon_1+\epsilon_0)/2\)。Lean 核验此均值界。实现时首先检查第二期各臂是否有独立复位证据。只有一次共同的「停用」或路由标签改变，无法定量推出 \(\epsilon_z\)。Rohmeyer 的交叉试验模型为当前处理、时期和前次处理各设参数。Google 原始方法文档也明确恢复广告设置后会继续观察可能残留的结果。这些是设计参照，本包的 \(\epsilon_z\) 须在具体系统中另校准。[交叉试验模型 §2.1](https://github.com/cran/Crossover/blob/7fbe52c3a714f99cea63fd760c105730519c7bae/vignettes/childs/Models.Rnw#L11-L26) · [冷却期原始方法](https://github.com/google/GeoexperimentsResearch/blob/abf2eac956072e55ad6a39b5fc5db5066b163858/vignettes/GeoexperimentsResearch-vignette.Rmd#L93-L111)

## 完全相同的已观察记录

取 \(f_0=f_1=a_0=1/4,a_1=3/4\)，观察平衡差为 \(1/4\)。若无残留，目标差等于 \(1/4\)。也可令新鲜的两条第二期路线同为 \(1/4\)，并让路线 0 经残留增加随后路线 1 的率。在两种构造中均可用同一个潜在均匀位给观察序列采样，产生完全相同的已观察联合数据，第二种目标差却为零。只用概率范围的可行区间为 \([-1/2,1/2]\)。独立证得每路线残留误差至多 \(1/8\) 后，才收紧为 \([1/8,3/8]\)。

在目标 3 上，首期可作为独立的无前次路线结果，但仍需分配日志、实际历史、输出及旁路控制才能解释。全交叉重启需保留每一轮的背景、先后分配、实际中介、复位时标及成功／失败、独立输出和记录遗失。没有这些字段的资料只可筛查测量或序列覆盖。

## 复验

把三个代码块依次保存为 `CrossoverAcceptance.lean`、`CrossoverAudit.lean`、`verify_crossover.py`。Lean 4.19.0 构建新模块并核对两个独立输入。Python 用有理数枚举 6,561 套观测率及校准组合，验证精确区间和两种完全同记录的潜在机制。

~~~bash
lake --no-cache build GCT.Causality.CrossoverCarryover
lake env lean --stdin -DwarningAsError=true < /path/to/CrossoverAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/CrossoverAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/verify_crossover.py
~~~

~~~lean
import GCT.Causality.CrossoverCarryover

open GCT.Causality.CrossoverCarryover

example :
    |balancedContrast (1 / 4) (1 / 4) (1 / 4) (3 / 4) -
      balancedContrast (1 / 4) (1 / 4) (3 / 8) (5 / 8)| ≤ (1 / 8 + 1 / 8 : ℝ) / 2 :=
  abs_balanced_contrast_error_le (1 / 4) (1 / 4) (1 / 4) (3 / 4) (3 / 8) (5 / 8)
    (1 / 8) (1 / 8) (by norm_num [abs_div]) (by norm_num [abs_div])

example (a b x y : ℝ) :
    |balancedContrast a b x y - balancedContrast a b x y| ≤ (0 + 0 : ℝ) / 2 :=
  abs_balanced_contrast_error_le a b x y x y 0 0 (by simp) (by simp)
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.CrossoverCarryover

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.CrossoverCarryover then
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


def contrast(first0, first1, late0, late1):
    return ((first1 - first0) + (late1 - late0)) / 2


def possible_direct(first0, first1, late0, late1, error0, error1):
    low0, high0 = max(0, late0 - error0), min(1, late0 + error0)
    low1, high1 = max(0, late1 - error1), min(1, late1 + error1)
    return contrast(first0, first1, high0, low1), contrast(first0, first1, low0, high1)


first0, first1, late0, late1 = F(1, 4), F(1, 4), F(1, 4), F(3, 4)
assert contrast(first0, first1, late0, late1) == F(1, 4)
assert possible_direct(first0, first1, late0, late1, 1, 1) == (F(-1, 2), F(1, 2))
assert possible_direct(first0, first1, late0, late1, F(1, 8), F(1, 8)) == (F(1, 8), F(3, 8))

grid = tuple(F(k, 8) for k in range(9))
for obs0, obs1, error0, error1 in product(grid, repeat=4):
    direct = [contrast(first0, first1, a, b) for a, b in product(grid, repeat=2)
              if abs(a - obs0) <= error0 and abs(b - obs1) <= error1]
    assert possible_direct(first0, first1, obs0, obs1, error0, error1) == (min(direct), max(direct))

def potential_outcomes(fresh_second_one):
    # Equal latent types. The data always include observed history 0 before the late route 1.
    seeds = [F(i, 16) for i in range(16)]
    records = [(int(u < first0), int(u < late1), int(u < first1), int(u < late0)) for u in seeds]
    fresh_late_difference = sum(int(u < fresh_second_one) - int(u < late0) for u in seeds) / F(16)
    return records, fresh_late_difference / 2


no_carryover = potential_outcomes(F(3, 4))
carryover = potential_outcomes(F(1, 4))
assert no_carryover[0] == carryover[0]
assert no_carryover[1] == F(1, 4) and carryover[1] == 0
print("6,561 observed/error grids and identical observed crossover records with different targets verified.")
~~~

新模块、两项独立输入、总导入和三项新声明的基础依赖检查均通过。公开装置另按实际重复记录和复位可审计性核验。
