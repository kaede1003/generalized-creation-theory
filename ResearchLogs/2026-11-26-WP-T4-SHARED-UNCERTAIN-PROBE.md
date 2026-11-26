# 目标 4 · 共用探测通道不确定时的收缩证书

从 `cb4d843` 接续 WP-T4-K。真实重置行可通过独立后测收紧。探测通道有校准误差时，若每行都各自挑选一个通道，会损失其稳定性提供的信息。本包处理只剩一条隐藏状态对比的情形。[固定探测通道](2026-11-26-WP-T4-RESET-HELDOUT-PROBES.md)

## 未知共用探测的精确检验

三个真实状态为 0、1、2。即刻读数独立确定每个重置行的第一格质量 \(a_i\)，写 \(R_i=(a_i,x_i,1-a_i-x_i)\)，其中 \(0\le x_i\le 1-a_i\)。所有初态共用一个未知的二值后测通道 \(m\in[0,1]^3\)，其独立标定范围是多面体 \(Am\le c\)，可约束不同坐标间的关系。后测试验的真实成功率在区间 \([l_i,u_i]\) 内。观测等式是
\[
 b_i=m_2+a_i(m_0-m_2)+(m_1-m_2)x_i.
\]

分别检查对比 \(d=m_1-m_2\) 的正、负和零三种情况。非零时，令 \(t=1/|d|\)、\(\theta=tm\)、\(\sigma=\operatorname{sgn}d\)。约束成为
\[
 t\ge1,\quad 0\le\theta_j\le t,\quad A\theta\le ct,\quad
 \theta_1-\theta_2=\sigma,\quad
 l_i t\le\theta_2+a_i(\theta_0-\theta_2)+\sigma x_i\le u_i t.
\]
这些约束连同 \(x_i\) 的范围均为线性。可行解必能以 \(m=\theta/t\) 还原，原可行解也能缩放到这一形式。零对比支用 \(m_1=m_2\)，此时后测对 \(x_i\) 无约束。对每个可行分支逐事件最大化行概率差，或用上界变量最小化最大行距，再在分支间取极值，即得与已知重置概率及正常核相容的最紧收缩上下界。若只要未知正常核的最坏界，将重置行距代入 WP-T4-I 的锐式。多个未定状态方向或同时未知的 \(a_i,m\) 可能留下双线性项，以上转换要求已知 \(a_i\) 和同一条隐藏对比。[未知正常核的锐界](2026-11-26-WP-T4-AUDITED-RESET-OVERLAP.md)

## 校准共用与漂移的不同预测

取 \(a_i=1/3\)、\(m=(1,u+g,u)\)，独立校准 \(u\in[0,1/2]\)、\(g\in[3/8,1/2]\)。同一批后测报告为 \((17/24,17/24,5/8)\)。若通道共用，报告差等于 \(g\) 乘隐藏质量差，故真实重置行距的最大值为 \(1/(12g)\)。对整个允许的 \(g\) 范围，设 \(u=1/4\) 即可构造两种报告对应的合法行。以 \(1/2\) 概率重置、正常核为恒等时，行 1 与 2 的正常质量差和重置质量差方向相同。达到一般混合界，部署收缩系数的确切范围为 \([7/12,11/18]\)。

若让每个初态从同一校准范围选择不同 \(u_i\)，同样报告可由不同重置行产生。取共同 \(g=1/2\)，高报告两行取 \(u_i=1/16\)，低报告一行取 \(u_i=7/16\)。两者隐藏质量完全分开，部署收缩系数为 \(5/6\)。反之用 \((5/16,5/16,3/16)\) 作偏置，三行重置均为均匀分布，部署系数为 \(1/2\)。这两个偏置向量之间连续插值，保持报告不变，覆盖整个区间 \([1/2,5/6]\)。所有重置行在状态 0 的质量相同，故恒等残量已迫使行 0、1 在该事件相差 \(1/2\)。这两界也是极值。

若仍是共用通道，且上述每个后测率分别有同时半宽 \(s\le1/24\)，最坏部署系数精确为 \(11/18+(8/3)s\)。报告跨度最多 \(1/12+2s\)，分母 \(g\) 至少 \(3/8\)。将两高报告各推高 \(s\) 且低报告压低 \(s\)，共用 \(u=1/4,g=3/8\) 可取到，并仍由合法重置行实现。这个模型要保证系数不超过 \(2/3\)，后测误差须控制在 \(1/48\) 或更小。允许按初态漂移的模型在零后测误差时已无法给这个保证。

更一般地，当即刻报告给每行相同的质量 \(a\)，为界定真实行距只需要后测通道共用及独立的严格正对比分离度 \(g_{\min}\)。若所有后测报告的真实跨度至多 \(\epsilon\)，行距上界是 \(\min(1-a,\epsilon/g_{\min})\)。分离度趋近零时，隐藏质量完全不交叠仍可有任意接近的后测率。采集时需独立制备至少两类已核验隐态进行对比标定，在实际使用的原初态、时间和后续命令之间检验探测稳定性。相同仪器和软件标签不单独保证稳定。

## 复验与证据范围

保存下段为 `verify_shared_probe.py` 并运行 `python3 -E /path/to/verify_shared_probe.py`。主复算用有理数验证共用与单独偏置的各 17 个值，包括端点，再核对五个误差半径。独立复核另推导了三个分支、四个端点及误差阈值。证书是数学结果，本包没有把任一真实装置的探测校准为这个区间。下一步适合审计带独立参考状态和共同探测时序的物理档案，取得实际的对比分离度和漂移边界。

~~~python
from fractions import Fraction as F
from itertools import combinations


def tv(a, b):
    return sum(abs(x - y) for x, y in zip(a, b)) / 2


def coefficient(rows):
    return max(tv(a, b) for a, b in combinations(rows, 2))


def deployed(rows):
    return tuple(tuple((x + (i == j)) / 2 for j, x in enumerate(row))
                 for i, row in enumerate(rows))


def rebuild(reports, offsets, contrast):
    assert F(3, 8) <= contrast <= F(1, 2)
    rows = []
    for b, u in zip(reports, offsets):
        assert 0 <= u <= F(1, 2)
        x = (b - F(1, 3) - F(2, 3) * u) / contrast
        row = (F(1, 3), x, F(2, 3) - x)
        assert min(row) >= 0 and sum(row) == 1
        m = (1, u + contrast, u)
        assert sum(a * s for a, s in zip(row, m)) == b
        rows.append(row)
    return tuple(rows)


reports = (F(17, 24), F(17, 24), F(5, 8))
for step in range(17):
    g = F(3, 8) + F(step, 128)
    r = rebuild(reports, (F(1, 4),) * 3, g)
    assert coefficient(r) == F(1, 12) / g
    k = coefficient(deployed(r))
    assert F(7, 12) <= k == F(1, 2) + F(1, 24) / g <= F(11, 18)
    if step == 0:
        assert k == F(11, 18)
    if step == 16:
        assert k == F(7, 12)

for step in range(17):
    t = F(step, 16)
    u = tuple((1 - t) * a + t * b for a, b in
              zip((F(5, 16), F(5, 16), F(3, 16)), (F(1, 16), F(1, 16), F(7, 16))))
    r = rebuild(reports, u, F(1, 2))
    assert coefficient(deployed(r)) == F(1, 2) + t / 3

for s in (F(0), F(1, 96), F(1, 48), F(1, 32), F(1, 24)):
    r = rebuild((reports[0] + s, reports[1] + s, reports[2] - s), (F(1, 4),) * 3, F(3, 8))
    k = coefficient(deployed(r))
    assert k == F(11, 18) + F(8, 3) * s
    assert (k <= F(2, 3)) == (s <= F(1, 48))
print('Shared and separate calibration ranges and sharp five-radius noise witness verified.')
~~~
