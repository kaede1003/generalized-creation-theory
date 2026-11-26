# 目标 4 · 用独立后测和时间标签校准重置

从 `ed46896` 接续。相同粗报告还可能对应不同真实重置。静置档案复算也说明实际操作标签没有完全确定后态。本包给出同一检测器经额外独立探测时如何收紧真实重置，并核查允许多次重置时必须记录的时间条件。[重置部分质量](2026-11-26-WP-T4-AUDITED-RESET-OVERLAP.md) · [静置档案](2026-11-26-WP-T4-BATTERY-REST-REPLAY.md)

## 重置相同读数的最坏情况

假设真实状态有限。每步以同样概率 \(p\) 实际重置，分配和送达均独立核验。若真实重置行 \(R_i\) 只通过稳定检测通道 \(E\) 报告 \(b\)，可行的真实重置行是
\[
 \mathcal F_b=\{r\ge0: r\mathbf1=1,\ rE=b\}.
\]
若所有锚定初态共用同一报告 \(b\) 且不约束未重置行，最坏部署收缩系数正好为 \(1-p+p\,\operatorname{diam}_{TV}(\mathcal F_b)\)。必要性按前包固定真实行的结果。取相距最大的两可行重置行给两个真实初态，并按分离事件分别放置未重置质量，即可达到。若报告随初态不同，逐对优化各自可行域。对指定状态事件 \(A\)，可独立求一个域中 \(r(A)\) 最大和另一个域中最小。对事件与初态再取最大得到精确预算；检测器若已知且报告约束为线性，每次是线性规划。

确定性粗检测下，两个可能报告 \(b_i,b_j\) 的真实行最坏距离为
\[
 1-\sum_{c:\,|E^{-1}(c)|=1}\min\{b_i(c),b_j(c)\}.
\]
单值粗格同时牵制两行，其余粗格允许分别放在不同细值。给共享粗报告 \((1/3,2/3)\) 而只有第一个格单值时，真实行直径为 \(2/3\)。这说明仅靠粗检测也可能得到部分物理收缩证书。单独相同的粗报告仍无法保证两条真实行相同。

## 原地和探测后的独立读出

在核验重置已完整送达之后，事前随机指定立刻读出，或执行一个已独立核验的真实操作 \(L\) 后读出。读出不应扰动状态，同一 \(E\) 用于所有时限。须保存中间额外命令、脱离公差或再次重置的记录。操作 \(L\) 的实际作用由独立的真值控制校准，不能只依拟合的待检转移自行证明。

多时限报告将可行域收紧为
\[
 \mathcal F_{\{b_h\}}=\{r\in\Delta(X):rL^hE=b_h\text{ 对每个校准时限 }h\}.
\]
同样可接入最坏行距和部署预算。若拼接观测映射 \([E,LE,\ldots]\) 在零和差行上单射，所有时限报告相同即约束真实后态行相同。若完整状态数 \(S\) 已知且重复的 \(L\) 已可信，前 \(S-1\) 个连续时限从 0 起已判定对各初态差行的精确零信号；由该不变空间的 Cayley–Hamilton 递推，不会出现后续才有的独立线性信号。报告不精确时更多数据仍可收紧误差区间。[多时限维数条件](2026-11-26-WP-T4-FINITE-HISTORY-RANK.md)

三态见证令 \(E\) 只报告是否为 0，\(L\) 将 0、1 都转到 0，令 2 保持。立刻读出概率 \(a=r_0\)，一次探测后 \(b=r_0+r_1\)，恢复 \((a,b-a,1-b)\)。前一粗报告反例中的两真实行立刻都得 \(1/3\)，但探测后分别得 \(1,1/3\)。若两锚定行的 \(a,b\) 差分别校准在 \(\epsilon_a,\epsilon_b\) 内，则真实总变差不超过其和，来自 \(\tfrac12(|\Delta a|+|\Delta b-\Delta a|+|\Delta b|)\)。反号非零误差且报告在概率域内部可达到。实际测量只够验证该范围时，应保留区间。

## 记录到的重置时间及后续指令

即使每次确实达到同一物理重置状态，不同后续命令也会消除重叠。二元反例令重置一律到 0，普通操作翻转。初态 0 的两步顺序为先重置后翻转，初态 1 的次序相反。两边总是成功重置，末态仍完全相反。

把已核验的重置时点和此后共同的实际命令记录合成有限标签 \(c\)。若已经独立证实，同一标签下的末态条件律对所有初态共用，则令 \(q_i(c)\) 为起始行 \(i\) 落在核验标签的子概率。末态行距有界于
\[
 1-\sum_c\min(q_i(c),q_j(c)).
\]
对每个标签取共享子质量，经过同一末态律仍共享，剩余质量可自由。这是只给标签质量和共用末态律假设时的最坏锐界；可将占优的一边的各标签放在各自不同末端，未核验质量亦放相反末端。若另有独立的末态律数值，预算还可缩小。标签是否终止于哪一次重置须事前定义，不宜直接按事后「最后一次」分组并假定剩余状态不受选择。

时间独立性也影响重复衰减。对未重置恒等、重置为共同均匀行的二元装置，若每一时步重新独立抽重置位，则行距为 \((1-p)^h\)；若一次运行只抽一个共同门，决定整次都重置或都不重置，每步边缘概率仍为 \(p\)，从第 1 步起行距却一直为 \(1-p\)。须把同次实际分配日志连起来，并核验每步相对过去记录的条件随机化。

## 复验与接续

把以下存为 `verify_reset_probes.py`，用 Python 3 执行。固定例子检查探测逆解及公差、81 组粗检测质量、81 组时间标签配置及两种随机时序。这里是数学及合成复算。实际线继续寻找重置后能独立指定诊断操作、记录可见状态和留出读出的架构；若重复时限无辨识增益，换一个已独立校准的探测操作。

~~~python
from fractions import Fraction as F
from itertools import product


def tv(first, second):
    return sum(abs(a - b) for a, b in zip(first, second)) / 2


first, second = (F(1, 3), F(2, 3), 0), (F(1, 3), 0, F(2, 3))
def probe(row):
    return row[0], row[0] + row[1]


assert probe(first)[0] == probe(second)[0]
assert probe(first)[1] == 1 and probe(second)[1] == F(1, 3)
assert tv(first, second) == F(2, 3)
left, right = (F(3, 10), F(3, 10), F(2, 5)), (F(7, 20), F(1, 5), F(9, 20))
errors = [abs(a - b) for a, b in zip(probe(left), probe(right))]
assert errors == [F(1, 20), F(1, 20)]
assert tv(left, right) == sum(errors) == F(1, 10)

# Coarse fibers: first label singleton; second permits disjoint hidden-state assignments.
for a, b in product([F(i, 8) for i in range(9)], repeat=2):
    first, second = (a, 1 - a, 0), (b, 0, 1 - b)
    assert tv(first, second) == 1 - min(a, b)

# Matching labels include reset time and verified suffix. Brute force deterministic
# two-output tails and any remaining unverified destinations.
weights = [F(0), F(1, 4), F(1, 2)]
for a0, a1, b0, b1 in product(weights, repeat=4):
    def final_probability(q0, q1, tails, dirty):
        return q0 * tails[0] + q1 * tails[1] + (1 - q0 - q1) * dirty
    ensured_overlap = min(a0, b0) + min(a1, b1)
    observed_max = max(
        abs(final_probability(a0, a1, (x, y), da) - final_probability(b0, b1, (x, y), db))
        for x, y, da, db in product((0, 1), repeat=4)
    )
    assert observed_max == 1 - ensured_overlap

p = F(1, 2)
normal_identity = ((1, 0), (0, 1))
uniform_reset = ((F(1, 2), F(1, 2)),) * 2
for horizon in range(1, 9):
    run_gate = tuple(tuple(p * r + (1 - p) * i for r, i in zip(a, b))
                     for a, b in zip(uniform_reset, normal_identity))
    fresh_gate = tuple(tuple((1 - (1 - p)**horizon) * r + (1 - p)**horizon * i
                            for r, i in zip(a, b)) for a, b in zip(uniform_reset, normal_identity))
    assert tv(*run_gate) == F(1, 2) and tv(*fresh_gate) == F(1, 2)**horizon
# Same reset to 0, but one normal flip occurs after it for only one start.
def finish(start, operations):
    state = start
    for operation in operations:
        state = 0 if operation == "reset" else 1 - state
    return state

assert finish(0, ("reset", "flip")) == 1
assert finish(1, ("flip", "reset")) == 0
print("Probe inverse, 81 coarse fibers, 81 timing-label cases and reset schedules verified.")
~~~
