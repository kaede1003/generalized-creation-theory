# 目标 3 · 中介粗分如何制造排除冲突

从 `e9abafe` 接续。肯尼亚资料把实际付款压缩为「末次访谈前有没有付款」，不同金额和节奏因此合并。本包追问，真实返回若只依赖一个细分中介，粗分读数何时已足够，何时即使独立随机分配也会读出相反结果。[普通试验复算](2026-11-26-WP-T3-KENYA-THREE-ARM-RECORDS.md)

## 可识别的状态分辨率

令 \(V_z\) 为实际细分状态，\(M_z=g(V_z)\) 是记录的粗分状态。同一潜在类型 \(t\) 在各臂共用细分返回函数 \(f_t\)。若 \(f_t\) 在该类型实际可达的每个粗分格内恒定，则能用粗分状态表达同一返回。反之，一个粗分格内可达的细分状态若导向两个输出，粗分排除条件即会失败。用同一个函数向格外扩展时，未实际到达的状态不限制这个判据。

已精确记录 \(V\) 与 \(Y\) 时，细分冲突必然是粗分冲突，因为相同 \(V\) 必给相同 \(g(V)\)。即使只知边缘，记录细分状态后所需的最少例外率也不会变大。任一粗分联结均可用各臂给定 \((M,Y)\) 下的条件细分分配提升成细分联结，保持粗分冲突率，再用上述包含关系。若细分状态完全不可见，可以在任何粗分类型里附上一个标签，事先用不同标签对应不同结果。标签能构造数学上的纯细分返回解释，需要独立记录与设值才能当作物理通道。Lean 核验同一试次律上的包含不等式和不可见标签构造。[Lean 源码](../GCT/Causality/RefinedMediator.lean)

## 只知道细分状态的可能个数

额外假设实际 \(V\) 未按试次记录，每个臂能自由采用其粗分格内的任意细分值。令 \(n_m=|g^{-1}(m)|\)，令 \(S_m\) 是某潜在类型在粗分格 \(m\) 出现的全部输出值。该类型可由纯细分中介实现，当且仅当 \(|S_m|\le n_m\) 对每个 \(m\) 成立。必要性来自不同输出需用不同细分值。充分性是把 \(S_m\) 单射到相应格，按单射指定返回函数并补完其余值。这里函数和单射均可随潜在类型变化。若要求所有类型共用同一函数，同格的输出集合应在全部干净类型上取并集。若独立校准限制了每个臂可达到的细分值，应加入这些限制。

只给各臂边缘表时，可把上一包的「函数图」推广为「每个粗分格上允许有限个输出的图」。枚举含有至多 \(n_m\) 个输出的格内集合，按图之间的邻域容量求最大干净质量。每份共同干净权重可按该图在每臂分配，再在每一潜在类型内用单射实现。在二值输出下，只要每个实际有质量的格都有至少两个可用细分状态，单靠粗分联合表就无法给纯细分模型正的例外下界。[全臂容量证明](2026-11-26-WP-T3-RESPONSE-TYPE-COUPLING.md)

若恰有一个单值粗分格 \(s\)，其余有质量的格至少有两个可用细分值，锐界可直接写出

\[
e_* = \max\bigl(0,\,\max_z p_z(s,0)+\max_z p_z(s,1)-1\bigr).
\]

两种输出在单值格中无法同属于干净类型。取分别使概率最大的两组事件，交集给出下界。要达到下界，用共同的单位区间为各臂分配类型，第 \(z\) 臂在区间左端放长度 \(p_z(s,0)\) 的单值格零输出，在右端放长度 \(p_z(s,1)\) 的单值格一输出，其余格填中间。两类单值输出区间的交叠恰达公式，其他格可在细分状态上容纳两个输出。有限臂的所有分界点形成有限试次律。

## 最小反例与采集变化

两臂粗分联合格为 \((3,0,1,0)/4\) 与 \((0,3,1,0)/4\)。两臂均有两个粗分格，粗分模型至少需 \(1/2\) 例外。若只把格 0 分成两个细分值，令质量 \(3/4\) 的类型在两臂分别采用这两个值，固定函数分别输出 0 和 1。余下 \(1/4\) 在两臂使用格 1 的同一细分值并输出 0。细分纯中介可精确实现全部边缘。若将上述两个二值输出移到仍只有一个细分值的格，例外下界仍为 \(1/2\)。单一粗分格内两个细分值的确定性相反返回可把粗分例外率推至 1。

这改变采集顺序。先独立测量实际细分状态与仪器误差，固定一个有物理意义的嵌套分辨率，再同试次记录输出。用独立校准记录细分格的实际重现性。如果所谓细分状态只在输出后推断，标签构造本身就说明这个分辨率无助于归因。新的设备档案筛选优先看请求与实际状态可否分开、读出是否同步、有没有重复操作及带真值的校准。下一项处理切点附近的测量误差和模糊分箱，在取得适合记录后做普通装置对照。

## 局部复验

Lean 4.19.0 核验有限试次律上的条件结论。将两个 Lean 块保存为 `RefinementAcceptance.lean` 与 `RefinementAudit.lean`，将 Python 块保存为 `refinement-check.py`，从仓库根目录运行以下命令。Python 对上述反例和固定种子生成的 96 个单值格案例枚举同权联结，与公式对照。一般锐性由前面的构造给出。

~~~bash
lake --no-cache build GCT.Causality.RefinedMediator
lake env lean --stdin -DwarningAsError=true < /path/to/RefinementAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/RefinementAudit.lean
lake env lean GCT.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
python3 -E /path/to/refinement-check.py
~~~

~~~lean
import GCT.Causality.RefinedMediator

open GCT.Entropy GCT.Causality.RefinedMediator

example {Trial : Type*} {trials : Finset Trial}
    (law : Distribution trials) (mediator outlet : Bool → Trial → Bool) :
    predicateProbability law (returnViolation mediator outlet) ≤
      predicateProbability law (returnViolation (fun _ _ => ()) outlet) :=
  refined_violation_le_coarse law mediator outlet (fun _ => ())

example {Trial : Type*} {trials : Finset Trial}
    (law : Distribution trials) (mediator outlet : Bool → Trial → Bool) :
    predicateProbability law
      (returnViolation (fun arm trial => (mediator arm trial, outlet arm trial)) outlet) = 0 :=
  tagged_mediator_violation_eq_zero law mediator outlet
~~~

~~~lean
import Lean.Util.CollectAxioms
import GCT.Causality.RefinedMediator

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if env.allImportedModuleNames[idx.toNat]! == `GCT.Causality.RefinedMediator then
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
from itertools import permutations, product
from random import Random


def fine_violation(records, fiber_size):
    return any(
        len({y for m, y in records if m == bin_id}) > capacity
        for bin_id, capacity in fiber_size.items()
    )


def attainable(arms, fiber_size):
    size = len(arms[0])
    minimum = min(
        sum(fine_violation(records, fiber_size) for records in zip(arms[0], *later))
        for later in product(*(set(permutations(arm)) for arm in arms[1:]))
    )
    return F(minimum, size)


arms = (((0, 0),) * 3 + ((1, 0),), ((0, 1),) * 3 + ((1, 0),))
assert attainable(arms, {0: 1, 1: 1}) == F(1, 2)
assert attainable(arms, {0: 2, 1: 1}) == 0
assert attainable(arms, {0: 2, 1: 2}) == 0
positive = (((1, 0),) * 3 + ((0, 0),), ((1, 1),) * 3 + ((0, 0),))
assert attainable(positive, {0: 2, 1: 1}) == F(1, 2)
print("Coarse / latent fine minimum:", F(1, 2), 0)

rng = Random(137)
cells = tuple(product(range(2), repeat=2))
for k in (2, 3, 4):
    for _ in range(32):
        arms = tuple(tuple(rng.choices(cells, k=4)) for _ in range(k))
        a = max(arm.count((1, 0)) for arm in arms)
        b = max(arm.count((1, 1)) for arm in arms)
        assert attainable(arms, {0: 2, 1: 1}) == max(F(0), F(a + b - 4, 4))
print("96 joint integer-coupling checks for the singleton formula passed.")
~~~

新模块构建、两条外部 Lean 输入、总导入和库词面检查均通过。四项新声明仅使用允许的基础依赖。独立数学复核与整数联结枚举均确认了单值格界。
