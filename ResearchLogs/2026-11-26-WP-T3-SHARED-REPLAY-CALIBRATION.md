# 目标 3 · 部分标定下的多路线共同回放检验

从 `4c129f4` 接续。T149 只用细记录总变差和响应幅度。若实际记录和独立回放都已提供逐细类区间，本包检验所有路线能否共用一套响应。不同路线各自挑选回放函数会放宽同层假设。[粗记录界](2026-11-26-WP-T3-COARSE-ORDINARY-RESPONSE.md)

## 竞争预测与采集条件

固定分配前背景和一个共同粗格。预先登记有限细记录 \(t=1,\ldots,n\)。在路线 \(z\) 上，独立确认实际送达的细律 \(p_z\) 属于归一化盒 \(P_z=\{p:\ell_z\le p\le u_z,\ \sum_t p_t=1\}\)。各路线的分布约束是独立可选的集合。独立的回放数据把共用二值响应 \(q\) 限在 \([0,1]^n\) 中的多面体 \(Q\)，可包含逐值界和线性校准关系。两套资料中的细类、背景、实际设值和后续读出定义须一致。没有进一步约束的正常同层解释预测每条路线的成功率 \(r_z=p_z\cdot q\)，且一次选择的 \(q\) 同时适用于全部路线。

候选反馈实验须另有独立记录，显示候选状态经随机分配被实际设定，普通细接口被固定或落在上述校准范围，且路线身份与候选状态的设定通道对普通接收端隔离。举例可事前规定中间臂有一个正的额外返回量 \(\beta\)，其余臂无此返回，形成 \(r_z=p_z\cdot q+\beta\mathbf1_{z=1}\)，同时约束合法率和预定的 \(\beta\) 范围。比较该范围与 \(\beta=0\) 两组预测。实际送达、回放响应、主试次的结果以及漏记与失败各自记录，并按独立实验单元给同时概率区间。这里的同层检验针对覆盖的正常接口。遗漏的状态、逐路线回放漂移或校准失败也可造成拒绝，须在归因前独立定界。共同粗格条件若随分配变化，也需要处理背景选择或独立验证响应稳定。

## 共同排序下的精确判据

设主试次的各臂率区间为 \([L_z,U_z]\)。按某个排列 \(\pi\) 加上弱序约束 \(q_{\pi(1)}\le\cdots\le q_{\pi(n)}\)。分别从 \(\ell_z\) 出发，按此顺序或反序优先填满 \(u_z-\ell_z\) 的剩余容量，直至归一，得到固定的 \(p_z^-\) 和 \(p_z^+\)。盒非空的条件是区间合法且 \(\sum\ell_z\le1\le\sum u_z\)。\(p_z^-\cdot q\) 和 \(p_z^+\cdot q\) 是在该顺序下真实可达的最低和最高率。证明将期望展开为最小响应加上各相邻响应差乘其后缀质量。低值优先同时使所有后缀质量最小，反向填充同时使其最大。每个中间率由两行的凸组合达到，个别响应相同的项权重为零。

因此精确相容当且仅当至少一个排序下有线性可行解
\[
 q\in Q,\qquad p_z^-\cdot q\le U_z,\qquad p_z^+\cdot q\ge L_z\quad(\text{每条路线}).
\]
必要性取真实 \(q\) 的排序。充分性在每个臂独立选择两个区间中的交点，再用凸组合构造 \(p_z\)。\(\beta\) 模型在对应的两边加同一线性偏移即可处理。若有多粗格且回放参数跨格共享，保留同一组参数并联立排序与格内约束。方案适用于较少的一组预登记细类，最坏需检查 \(n!\) 个排序。若两臂标定存在明确的联合约束，或概率表示不可任意插值的整数配额，逐臂插值的精确性需要另外检查。

## 两个反例

同一粗格内只登记两个细值。三路线的细值 1 概率以 \((1/4,1/2,3/4)\) 为中心，半宽 \(1/64\)。三结果率以 \((3/8,1/2,9/16)\) 为中心，半宽 \(1/256\)。独立回放允许 \(q_0\in[1/4,3/8]\)、\(q_1\in[5/8,3/4]\)。各对分别以 \((q_0,q_1)=(1/4,3/4),(3/8,5/8),(9/32,21/32)\) 实现 01、12、02 的中心值。若三臂共享响应，细概率相邻差都在 \([7/32,9/32]\)，前一结果差迫使斜率 \(q_1-q_0\ge5/12\)，后一结果差迫使斜率 \(\le9/28\)。三臂在整个区间内无解。对三个中心值而言，可在中间臂加入 \(1/32\)，用 02 的同一响应实现指定额外量。这个合成差异体现有明确量级的竞争预测。

另取三细概率以同样三中心为基准，半宽 \(1/16\)。两回放率都在 \([1/4,3/4]\)。两种相反的回放排序各能实现 \((3/8,17/32,5/8)\) 与 \((5/8,17/32,3/8)\)。中点 \((1/2,17/32,1/2)\) 无解。因为两端细概率在所有可行完成中都不同，两端率相等迫使回放率相等，也迫使中间率同值。这给出一般可行集合非凸的例子。

## 复算及下一步

以下代码保存为 `check_chambers.py`，使用 Python 和 SciPy 1.17.0，运行 `python3 -E /path/to/check_chambers.py`。有理数对照枚举核查 120 个归一化盒的填充极值，再作数值线性可行性比较。独立复核另用有理数二维顶点检查三对、三臂拒绝和并列边界，并用 112 个种子盒交叉核对。上述证据均为数学。真实资料先筛查独立激励、送达、物理读出及重复单位，现实档案结果另包登记。未取得完整数据前，合成结果只确定下一轮区分力和最低采集条件。

~~~python
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from scipy.optimize import linprog


def greedy(box, order):
    lower, upper = box
    mass = list(lower)
    remaining = 1 - sum(mass)
    for t in order:
        added = min(remaining, upper[t] - lower[t])
        mass[t] += added
        remaining -= added
    assert remaining == 0
    return mass


def compatible(law_boxes, rate_bands, replay_bands):
    n = len(replay_bands)
    fits = []
    for order in permutations(range(n)):
        rows, limits = [], []
        for first, second in zip(order, order[1:]):
            row = [0] * n
            row[first], row[second] = 1, -1
            rows.append(row)
            limits.append(0)
        for law_box, (lower_rate, upper_rate) in zip(law_boxes, rate_bands):
            rows.extend((greedy(law_box, order), [-p for p in greedy(law_box, order[::-1])]))
            limits.extend((upper_rate, -lower_rate))
        res = linprog([0] * n, A_ub=rows, b_ub=limits, bounds=replay_bands, method='highs')
        if res.success:
            fits.append(order)
        else:
            assert res.status == 2, res.message
    return fits


def binary_box(a, b):
    return ((1 - b, a), (1 - a, b))


def around(center, radius):
    return center - radius, center + radius


def exact_band(values):
    return [(v, v) for v in values]


rng = Random(20261126)
checks = 0
for width in (2, 3, 4):
    for _ in range(40):
        baseline = [0] * width
        for _ in range(6):
            baseline[rng.randrange(width)] += 1
        lo = [rng.randint(0, v) for v in baseline]
        hi = [rng.randint(v, 6) for v in baseline]
        integer_laws = [counts for counts in product(*(range(a, b + 1) for a, b in zip(lo, hi)))
                        if sum(counts) == 6]
        q = [F(rng.randrange(6), 5) for _ in range(width)]
        order = sorted(range(width), key=q.__getitem__)
        box = tuple([F(i, 6) for i in row] for row in (lo, hi))
        all_rates = [sum(q[i] * F(counts[i], 6) for i in range(width)) for counts in integer_laws]
        small = sum(a * b for a, b in zip(greedy(box, order), q))
        large = sum(a * b for a, b in zip(greedy(box, order[::-1]), q))
        assert (small, large) == (min(all_rates), max(all_rates))
        checks += 1
assert checks == 120

centers = [F(1, 4), F(1, 2), F(3, 4)]
rate_center = [F(3, 8), F(1, 2), F(9, 16)]
laws = [binary_box(*around(x, F(1, 64))) for x in centers]
rates = [around(x, F(1, 256)) for x in rate_center]
replay = [(F(1, 4), F(3, 8)), (F(5, 8), F(3, 4))]
for (a, b), (q0, q1) in zip(((0, 1), (1, 2), (0, 2)),
                            ((F(1, 4), F(3, 4)), (F(3, 8), F(5, 8)), (F(9, 32), F(21, 32)))):
    assert all(rate_center[i] == q0 + centers[i] * (q1 - q0) for i in (a, b))
    assert compatible([laws[a], laws[b]], [rates[a], rates[b]], replay) == [(0, 1)]
assert not compatible(laws, rates, replay)
assert F(15, 128) / F(9, 32) == F(5, 12) > F(9, 28) == F(9, 128) / F(7, 32)

laws = [binary_box(*around(x, F(1, 16))) for x in centers]
replay = [(F(1, 4), F(3, 4))] * 2
assert compatible(laws, exact_band((F(3, 8), F(17, 32), F(5, 8))), replay) == [(0, 1)]
assert compatible(laws, exact_band((F(5, 8), F(17, 32), F(3, 8))), replay) == [(1, 0)]
assert not compatible(laws, exact_band((F(1, 2), F(17, 32), F(1, 2))), replay)
assert compatible(laws, exact_band((F(1, 2),) * 3), replay) == [(0, 1), (1, 0)]
assert compatible([((1,), (1,))], [(F(1, 3), F(1, 3))], [(0, 1)]) == [(0,)]
print('120 exact greedy interval checks, all pairs, joint rejection, both orders, tie and singleton passed.')
~~~
