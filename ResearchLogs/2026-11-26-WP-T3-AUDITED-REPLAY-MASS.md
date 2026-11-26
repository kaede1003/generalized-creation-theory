# 目标 3 · 用逐细类的已核验正常质量检验共同回放

从 `c50bbbb` 接续。实测档案显示，在同一个粗类别内，质量异常会集中到具体记录。全组失败上界无法指出正常质量落在哪些细类。本包求两种信息同时可用时的精确共同回放判据。[实测力及质量标记](2026-11-26-WP-T3-MEASURED-IMPACT-REPLAY.md) · [无例外的共同回放](2026-11-26-WP-T3-SHARED-REPLAY-CALIBRATION.md)

## 正常子行的精确范围

固定一个背景和粗条件组。第 \(z\) 臂普通细类的正常子行是 \(x_z\)。质量核验独立给出同时约束 \(\ell_z(t)\le x_z(t)\le u_z(t)\)，总质量满足 \(1-e_z\le\sum_t x_z(t)\le 1\)。有精确测得的全体细律时，可用它作为逐类上限之一。正常部分共享独立回放给出的 \(q\in Q\subseteq[0,1]^n\)，其中 \(Q\) 为多面体。例外的输出任意。因此全组率是
\[
 r_z=x_z\cdot q+v_z,\qquad 0\le v_z\le1-\sum_t x_z(t).
\]
主试次率按全部分配的相应组归一，质量诊断本身不删除任何试次。这里的充分性要求各臂的正常子行可独立在上述盒内选择，且例外不另受当格的输出约束。

令 \(s_z=\max(1-e_z,\sum_t\ell_z(t))\)。坐标界合法时，该臂可行恰在 \(s_z\le\min(1,\sum_t u_z(t))\)。任何合法子行都可逐格缩到总量 \(s_z\)，仍保留各格已核验下限。若移除的向量为 \(d\ge0\)，设 \(x'_z=x_z-d\)、\(v'_z=v_z+d\cdot q\)，则原全组率保持，且 \(v'_z\le1-s_z\)。反过来总量恰为 \(s_z\) 的行已经满足原条件。因此只需核对这一固定总量，这是对允许的数学模型取极值，实际数据保留原质量标签。

对共享响应的每个弱排序，按从低到高及从高到低的次序填满正常质量的剩余容量，直到 \(s_z\)，得到 \(x_z^-\)、\(x_z^+\)。零总量时两者为零。顺序填充同时极化所有后缀质量，因此对固定 \(q\)，全组率的精确范围为
\[
 [x_z^-\cdot q,\ 1-s_z+x_z^+\cdot q].
\]
每个中间率由正常子行和例外成功量的线性插值实现。将该区间与每臂观测率区间交叉，并在所有臂保留同一个 \(q\)，得到按弱序枚举的精确线性可行性。复杂度取决于实际登记的细类规模。如果已有同试次结果对例外成功率的约束，或观测到跨格相互关联的质量限制，应将那些约束另行纳入，不能把这里的充分性直接用于受额外约束的数据。

## 严格缩小允许范围的见证

同一粗格有两个细值。每臂的全体细律均为 \((1/2,1/2)\)，例外率至多 \(1/4\)，两细响应可以在 \([0,1]\) 任取。只知道总体例外率时，正常质量取 \(3/4\)，两臂正常子行可分别为 \((1/2,1/4)\) 和 \((1/4,1/2)\)。用共同 \(q=(0,1)\) 及 \(v=(0,1/4)\) 正好实现 \((1/4,3/4)\)。一般允许的共同输出差最大为 \(1/2\)。

若两个臂都独立核实细值 0 的正常质量至少 \(49/100\)，固定最小正常总量时，该格的可移动宽度只剩 \(1/100\)。共同响应下输出差不超过 \(1/4+(1/100)|q_1-q_0|\le26/100\)。取 \(q=(0,1)\)、子行 \((1/2,1/4)\) 和 \((49/100,26/100)\)，以及 \(v=(0,1/4)\)，达到 \((1/4,51/100)\)。观测 \((1/4,3/4)\) 因而拒绝带这两项独立校准的同层模型。若只核实一个臂的正常质量，仍可选择前述无额外质量核验的端点，使两率相差 \(1/2\)。

要在目标 3 使用这个差异，应记录全部分配、实际细送达、独立正常判据以及共同回放和主结果。正常判据须有证据覆盖能绕过已登记通道的情形。单条信号无溢出，无法单独建立正常质量下限。候选反馈还需用独立候选操作预先写定增量，例如继续使用仅中间路线增加响应的对照。仅拒绝共同响应也可能源于普通路径遗漏。当前力与加速度档案没有这些候选操作及路线测量，不能代入见证的数值。[独立候选设值的竞争预测](2026-11-26-WP-T3-SHARED-REPLAY-CALIBRATION.md#竞争预测与采集条件)

## 复验与下一步

将下段保存为 `check_clean_boxes.py` 并运行 `python3 -E /path/to/check_clean_boxes.py`。有理数枚举核验 120 个质量盒及两种相反回放顺序的见证。独立复核检查了质量释放、区间精确性及单臂核验边界，并另用有理数核对 89 个可行盒。本包是数学结果。按用户要求本轮在此结束。恢复时可把实际故障识别的误报、漏报区间接入逐格正常质量的上下限，然后只对有独立人工或传感真值的资料用该判据。

~~~python
from fractions import Fraction as F
from itertools import product
from random import Random


def fill(lower, upper, target, order):
    remaining = target - sum(lower)
    clean = list(lower)
    for i in order:
        inc = min(upper[i] - lower[i], remaining)
        clean[i] += inc
        remaining -= inc
    assert remaining == 0
    return clean


def dot(row, response):
    return sum(weight * q for weight, q in zip(row, response))


rng = Random(150)
checks = 0
for width in (2, 3, 4):
    for _ in range(40):
        baseline = [0] * width
        for _ in range(rng.randrange(9)):
            baseline[rng.randrange(width)] += 1
        lower = [rng.randint(0, v) for v in baseline]
        upper = [rng.randint(v, 8) for v in baseline]
        target = max(rng.randint(0, sum(baseline)), sum(lower))
        response = [F(rng.randrange(5), 4) for _ in range(width)]
        order = sorted(range(width), key=response.__getitem__)
        feasible = [row for row in product(*(range(a, b + 1) for a, b in zip(lower, upper)))
                    if target <= sum(row) <= 8]
        lower_rate = min(dot(row, response) for row in feasible)
        upper_rate = max(8 - sum(row) + dot(row, response) for row in feasible)
        assert lower_rate == dot(fill(lower, upper, target, order), response)
        assert upper_rate == 8 - target + dot(fill(lower, upper, target, order[::-1]), response)
        checks += 1
assert checks == 120

q = (F(0), F(1))
full = (F(1, 2), F(1, 2))
target = F(3, 4)
allowed_exception = 1 - target
unverified_low, unverified_high = (F(1, 2), F(1, 4)), (F(1, 4), F(1, 2))
assert dot(unverified_low, q) == F(1, 4)
assert dot(unverified_high, q) + allowed_exception == F(3, 4)
audit = (F(49, 100), F(0))
for q in product((F(0), F(1)), repeat=2):
    order = sorted(range(2), key=q.__getitem__)
    low = dot(fill(audit, full, target, order), q)
    high = dot(fill(audit, full, target, order[::-1]), q) + allowed_exception
    assert high - low == allowed_exception + F(1, 100) * abs(q[1] - q[0])
    if q == (0, 1):
        assert (low, high) == (F(1, 4), F(51, 100))
    if q == (1, 0):
        assert (low, high) == (F(49, 100), F(3, 4))
print('120 clean-mass boxes, common response range and exact audit witness passed.')
~~~
