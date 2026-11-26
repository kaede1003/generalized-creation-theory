# 目标 3 · 多条前置路线与新鲜基线对照

从 `35faacf` 接续。全交叉的两期重复记录仍可能受前一条路线影响。这里检验增加重复序列 \(00\)、\(11\) 和同一第二期的无写入基线后，可以识别什么。轴承与机器人资料仅提供测量或复位设计的参照。[随机交叉残留](2026-11-26-WP-T3-CROSSOVER-CARRYOVER.md) · [重复装置资料](2026-11-26-WP-T3-RESETTABLE-BENCH-RECORDS.md)

## 两路线四格的局限

在共同分配前总体内随机分配前次路线 \(w\) 和当次路线 \(z\)。分别核对每格的正分配概率、实际送达、复位历史、输出时限与旁路。若当次分配随前次历史而变，需要按已知的序贯分配律标准化各格至共同目标总体。记第二期事件率 \(a_{wz}\)，目标是同一时期从新鲜基线开始时两条路线的率差 \(b_1-b_0\)。四格可比较每个前次路线下的当次路线差，也可比较同一当次路线的不同前次处理；它们还允许检查已观察的交互作用。

固定第二期四格
\[
(a_{wz})=\begin{pmatrix}1/4&3/4\\3/8&7/8\end{pmatrix}.
\]
当次路线差在两个前次路线下均为 \(1/2\)，已观察交互为零。新鲜率 \((1/4,3/4)\) 与 \((1/4,1/4)\) 都可以配出这同一张表，只需将未观测残留分配成 \(a_{wz}-b_z\)。设定任意 \((b_0,b_1)\in[0,1]^2\) 仍可重现已观察各组，因为未经该前次操作的新鲜结果没有被观测，且各臂残留没有上界。如果有独立理由约束残留均值只依前次路线、不依当次路线，则任一行的路线差等于新鲜差。观察到两行差相同无法建立这个结构性前提。

## 添加同期开关或空操作基线

让一部分试次随机进入前次空操作／新鲜参照 \(N\)，随后仍随机进入两条当次路线。参照处在同一时期，独立验证复位范围、占用时间、实际中介与兼容的下游测量。若参照本身还有已校准的残留，和其他前次处理使用同一记账方式。给每个背景及每个开放的格一个独立带符号的残留区间 \(\ell_{wz}\le a_{wz}-b_z\le u_{wz}\)，则由全部已测前次处理得到
\[
\underline b_z=\max\bigl(0,\max_w(a_{wz}-u_{wz})\bigr),\qquad
\overline b_z=\min\bigl(1,\min_w(a_{wz}-\ell_{wz})\bigr).
\]
当且仅当区间都非空时有与边缘均值及给定残留相容的新鲜基线。直接在交集选取 \(b_0,b_1\)，为未观测的新鲜结果另行构造 Bernoulli 变量，并保留已有各组结果律即可。没有额外联结限制时，精确的新鲜当次路线差区间是 \([\underline b_1-\overline b_0,\overline b_1-\underline b_0]\)。空区间表明给定观测和校准前提不能同时为真，应复查分组、准备条件与测量，再做原因归属。多前次路线若都缺实际残留校准，只能比较已实施序列。

例如上表新增空操作两格都测得 \(1/4\)，独立证得误差分别不超过 \(1/16\)，新鲜差精确落在 \([-1/8,1/8]\)。原两个前次路线下的 \(1/2\) 差比新鲜基线允许的最大差还多 \(3/8\)。若只有一条当次路线进入参照，另一条仍需要自己的校准约束才能给出相同宽度的判断。样本误差、实际送达及旁路风险还需独立处理；此算例界不作真实层级归因。

## 启动条件与复算

预先记录是否分配到空操作、背景条件、两期对齐的采集时标、参与单元、完整随机分配、未执行与失访、前次动作的真实送达、经独立核验的复位范围、当次实际中介历史及后续输出。后续优先找同一期既有新鲜组又有连续执行组的实验归档，分别按实验资格和可复现实测登记。若只有控制程序，可检查其中哪些实际信号支撑校准，不从算法标签推断校准成立。

将以下存为 `verify_fresh_anchor.py` 并运行 `python3 -E /path/to/verify_fresh_anchor.py`。有理数复算核验四种共用同记录的未锚定模型、空操作参照、正负残留带及 1,296 个区间边界。此处均为数学与合成算例。

~~~python
from fractions import Fraction as F
from itertools import product


def allowed_fresh(cells):
    """Each cell is an observed rate and two signed carryover bounds."""
    lower = max([0, *(observed - high for observed, _, high in cells)])
    upper = min([1, *(observed - low for observed, low, _ in cells)])
    return None if lower > upper else (lower, upper)


observed = [[F(1, 4), F(3, 4)], [F(3, 8), F(7, 8)]]
contrasts = [b - a for a, b in observed]
assert contrasts == [F(1, 2), F(1, 2)]
assert observed[1][0] - observed[0][0] == observed[1][1] - observed[0][1] == F(1, 8)
for fresh in [(F(1, 4), F(3, 4)), (F(1, 4), F(1, 4)), (0, 1), (1, 0)]:
    shifts = [[rate - f for rate, f in zip(row, fresh)] for row in observed]
    assert [[f + delta for f, delta in zip(fresh, row)] for row in shifts] == observed

anchor = (F(1, 4), F(-1, 16), F(1, 16))
ranges = [allowed_fresh([(row[z], -1, 1) for row in observed] + [anchor]) for z in (0, 1)]
assert ranges == [(F(3, 16), F(5, 16))] * 2
assert (ranges[1][0] - ranges[0][1], ranges[1][1] - ranges[0][0]) == (F(-1, 8), F(1, 8))

grid = tuple(F(k, 8) for k in range(9))
error_bands = [(F(-1, 4), F(1, 8)), (0, F(1, 8)), (F(-1, 8), 0), (F(1, 4), F(1, 2))]
for a, b, band_a, band_b in product(grid, grid, error_bands, error_bands):
    admissible = [x for x in grid if band_a[0] <= a - x <= band_a[1] and band_b[0] <= b - x <= band_b[1]]
    assert allowed_fresh([(a, *band_a), (b, *band_b)]) == (
        (min(admissible), max(admissible)) if admissible else None
    )
print("Four unanchored mechanisms, a calibrated null arm and 1,296 interval checks passed.")
~~~
