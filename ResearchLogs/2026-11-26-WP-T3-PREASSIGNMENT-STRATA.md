# 目标 3 · 分配前背景对历史联结的限制

从 `2ea3407` 接续。同一潜在试次可以在两个请求下经历不同历史，但分配前已经确定的背景标签仍相同。本包把已观测且两臂共享的背景带入检验，量化盲目合并数据时可漏掉的差异。[对时与量化误差](2026-11-26-WP-T3-HISTORY-TIMING-BUDGET.md)

## 共享背景与两个最紧量

令 \(X\) 为在分配前测得、且不随路由改变的有限背景标签。目标总体权重 \(\lambda_x=P(X=x)\) 预先固定。每个正权重背景均需能接受两条写入路线，路由在其背景内部独立于潜在结果。估计两边时用同一目标权重标准化。设 \(e_x^*\) 是该背景内按同试次历史、结果联合律算出的精确最少例外。标定参数在计算前给定，响应函数允许依潜在类型含背景而变。则
\[
e^*_{\rm strata}=\sum_x\lambda_x e_x^*.
\]
任何共同联结在 \(X=x\) 条件下必须是该背景的可行联结，所以总例外率至少为上式。反过来分别取每个背景的最优联结，再以共同权重混合，达到这个界。忽略背景时可行联结还可跨背景匹配，因此最少例外率只能降低。保留更细的分配前背景可能进一步收紧。若不同背景共享额外的有限响应参数，则需另加共同约束。[条件联合历史算法](2026-11-26-WP-T3-JOINT-HISTORY-READOUT.md)

若只有每个背景的实际历史边缘，欲对条件输出率差绝对值的加权和作锐界，设条件干净、例外联结为 \(g^x_{ij},b^x_{ij}\)，在各背景内约束其历史行列边缘。然后最大化
\[
 \sum_x\lambda_x\sum_{i,j}(c^x_{ij}g^x_{ij}+b^x_{ij})
 \quad\text{并要求}\quad
 \sum_x\lambda_x\sum_{i,j}b^x_{ij}\le e.
\]
所得上界适用于 \(\sum_x\lambda_x|\mu_{1x}-\mu_{0x}|\)，因而也界住总体率差的绝对值。这里监测只给总体例外上界 \(e\)，只加一道共享约束。锐性用每个联结格的相容响应函数构造，再以 \(\lambda_x\) 混合。另有每背景独立失败校准时才为相应背景加单独约束。[只知历史边缘时的构造](2026-11-26-WP-T3-HISTORY-COUPLING-BUDGET.md)

## 合并可完全吞掉的反例

等权背景 \(X=0,1\)，两臂在每个背景都精确达到 \(H=X\)。第一臂的 \(Y=X\)，第二臂的 \(Y=1-X\)。每背景两输出全相反，故共同历史纯中介须在全部试次例外。同层不敏感解释同样需要 100% 例外。合并后两臂输出率各为 \(1/2\)，两份联合表分别为 \((1/2,0,0,1/2)\) 与 \((0,1/2,1/2,0)\)。若允许跨背景配对，可将两臂相同输出匹配，得到零例外。合并隐藏了两个方向相反的条件差。条件绝对差的加权和仍为 1。这是合成反例。

例外不必按同一比例分摊。背景 0 权重 \(1/4\) 且配对成本恒为零。背景 1 权重 \(3/4\) 且成本恒为 1。总体例外上界为 \(1/5\) 时，可把全部例外放入背景 0，总体率差预算达到 \(19/20\)。若误给每背景都设置条件例外率至多 \(1/5\)，只会算出 \(4/5\)。

分配后产出的标签不能用作上述不变背景。令随机分配 \(Z\) 与背景位 \(U\) 独立且均匀，实际输出 \(Y=U\)。若把分配后记录的标签 \(Z\mathbin{\rm xor}U\) 当背景，两边均可进入每个标签，但在标签内部看见的完整输出差完全由选择造成。实测须独立证明标签在分配前确定，保留全量分配和未知标签。覆盖不足的正权重背景要保留为缺失约束。

## 复验与下一项

将下面存成 `verify_strata.py`，从仓库根目录运行 `python3 -E /path/to/verify_strata.py`。代码独立核对条件与合并联合格，以及共享例外预算的数值差。有效的现实施加还需同试次的历史、输出与校准。下一项优先考虑事前分组权重可审计，且组内确有多条不同操纵路线的原始实验。只有同组多次复位且时序校准时，才考虑进一步限制个体的跨路线联结。

~~~python
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_mediator_exclusion import sharp_exception


def joint_mix(first, second, weights):
    return [weights[0] * a + weights[1] * b for a, b in zip(first, second)]


strata = [
    ([1, 0, 0, 0], [0, 1, 0, 0]),
    ([0, 0, 0, 1], [0, 0, 1, 0]),
]
weights = [F(1, 2), F(1, 2)]
pooled = [joint_mix(strata[0][arm], strata[1][arm], weights) for arm in range(2)]
conditional = [sharp_exception(arms)[0] for arms in strata]
assert conditional == [1, 1]
assert sum(w * e for w, e in zip(weights, conditional)) == 1
assert sharp_exception(pooled)[0] == 0
assert sum(pooled[0][1::2]) == sum(pooled[1][1::2]) == F(1, 2)
print("Pooled and within-stratum joint-law budgets:", 0, 1)

weights = [F(1, 4), F(3, 4)]
costs = [0, 1]
budget = F(1, 5)
baseline = sum(w * c for w, c in zip(weights, costs))
global_value = baseline + budget
equal_local_caps = baseline + sum(w * budget * (1 - c) for w, c in zip(weights, costs))
assert budget <= weights[0]
assert (global_value, equal_local_caps) == (F(19, 20), F(4, 5))
print("One common exception budget versus assuming one local cap per stratum:",
      global_value, equal_local_caps)

# A post-request label is not a common background even with both arms in each bin.
records = [(z, u, z ^ u) for z in (0, 1) for u in (0, 1)]
assert all(next(u for z, u, x in records if z == 0 and x == label) !=
           next(u for z, u, x in records if z == 1 and x == label) for label in (0, 1))
~~~
