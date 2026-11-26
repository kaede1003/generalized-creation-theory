# 目标 4 · 有误差的短时限一致能约束多远

从 `1073ec8` 接续。已知状态数时，一段精确报告律决定后续报告律。现实读出只在误差区间内一致，本包求短期误差向未来传递的界，并构造同样只有两个状态、同平稳分布，却不能从有限近似一致推出无限近似一致的见证。[精确维数与充分性](2026-11-26-WP-T4-FINITE-HISTORY-RANK.md)

## 递推误差的有限时限上界

令 \(s_t\) 为两个已声明有界状态模型同一报告量的差。给定次数 \(d\ge1\) 的递推，其全部特征根 \(\lambda_i\) 满足 \(|\lambda_i|\le r\le1\)。可用实际不变空间维数给 \(d\) 上界。若只知道随机状态核，根模不超过 1，因为随机核在符号质量上对 \(\ell^1\) 不扩张。重复根或复根也允许。

设最早 \(d\) 项均满足 \(|s_j|\le\varepsilon\)。令
\[
Q(z)=\prod_{i=1}^d(1-\lambda_i z)=\sum_k q_k z^k,\qquad
\sum_{t\ge0}s_tz^t=\frac{B(z)}{Q(z)}.
\]
由递推，\(B\) 次数小于 \(d\)，其第 \(j\) 项为 \(\sum_{k=0}^j q_k s_{j-k}\)。所以 \(|B_j|\le\varepsilon\sum_{k=0}^j\binom{d}{k}r^k\)。\(Q^{-1}\) 在第 \(m\) 项由 \(d\) 条等比级数的乘积给出，最多有 \(\binom{m+d-1}{d-1}\) 个单项式，每项模不超过 \(r^m\)。相乘得到任意时限的误差界
\[
 |s_t|\le\varepsilon\!
     \sum_{j=0}^{\min(t,d-1)}
       \left(\sum_{k=0}^j\binom{d}{k} r^k\right)
       \binom{t-j+d-1}{d-1}r^{t-j}.
\]
形式级数的系数恒等式不需先假设收敛。\(r=1\) 时给出随时限增长的多项式界，不能据此保住任意远的相同公差。率差还可与已知概率范围取较紧者。

## 全时限上界的独立条件

若独立校准相关不变空间的全部根落在共同的 \(r<1\)，卷积中可用 \(\max_j|B_j|\le\varepsilon(1+r)^d\) 及等比级数乘积和 \((1-r)^{-d}\)，给出
\[
 \sup_t|s_t|\le\varepsilon(1+r)^d(1-r)^{-d}.
\]
还可逐项上界倒数级数系数为 \((1-r)^{1-d}\)。把总和为 \(m\) 的弱分拆按其前 \(d-1\) 个坐标列出，\(r^m\) 不超过 \(r\) 的这 \(d-1\) 个坐标之和次幂；对这些坐标求所有非负值的和就是 \((1-r)^{1-d}\)。所以同样得到 \(\sup_t|s_t|\le d\varepsilon(1+r)^d(1-r)^{1-d}\)。两者可取较紧，均未声称是最紧常数。

完整级别差中若平稳报告基线不同，通常有根 1，应单独定界基线；比较制备差、已知共同平稳基线或零和扰动时可把相关衰减空间单独校准。一个可独立核验的充分条件是所有核行均含同一份比例至少 \(1-r\) 的共享重置概率。将共享部分扣掉后仍有随机核，对零和行作用的 \(\ell^1\) 因子便至多为 \(r\)。工程记录应核验实际随机重置发生和作用对象，不能只从已拟合的短报告率宣称有此保证。

## 两个正随机核的远期反例

取对称二元核 \(K(\lambda)\)，保留自身状态的概率为 \((1+\lambda)/2\)，翻转为 \((1-\lambda)/2\)。两模型有同一均匀平稳分布，并都从已制备实际初态 0 开始，读出完全准确。令 \(u=1-1/n\)，比较 \(K(u)\) 与 \(K(u^2)\)，\(n\ge2\)。两核每行严格为正；报告率差为
\[
 \frac{u^t-u^{2t}}{2}.
\]
对任意固定早期上限 \(H\)，其在 \(t\le H\) 至多为 \(H/(2n)\)，可任意小。到 \(t=n\) 时，差却趋于 \((e^{-1}-e^{-2})/2\)，约 0.116。每一固定模型各自都收敛；没有跨候选统一且远离 1 的衰减界，固定维数加任意小的有限误差不能得到一条趋零的无限时限统一公差。

## 复验与采集条件

将以下保存为 `verify_horizon_error.py` 并运行 `python3 -E /path/to/verify_horizon_error.py`。有理数复验含重复根、负根、零根和边界根，检查 40 个时限的时间误差界及三组精确概率核。下一经验问题是在正式对照中怎样独立审计共同重置的质量。这里是数学结果，真实系统的衰减未由此前的档案确定。

~~~python
from fractions import Fraction as F
from math import comb


def denominator(roots):
    coeff = [F(1)]
    for root in roots:
        coeff = [a - root * b for a, b in zip(coeff + [F(0)], [F(0)] + coeff)]
    return coeff


def envelope(t, degree, radius, error):
    return error * sum(
        sum(comb(degree, k) * radius**k for k in range(j + 1)) *
        comb(t - j + degree - 1, degree - 1) * radius**(t - j)
        for j in range(min(t, degree - 1) + 1)
    )


for roots in ((F(1, 2),), (F(3, 4), F(-1, 3)), (F(2, 3),) * 3,
              (F(1), F(-1), F(2, 5), F(0)), (F(0), F(0))):
    coeff = denominator(roots)
    d, radius, error = len(roots), max(map(abs, roots)), F(1, 128)
    sequence = [(-1)**i * error for i in range(d)]
    for t in range(d, 40):
        sequence.append(-sum(coeff[j] * sequence[t - j] for j in range(1, d + 1)))
    assert all(abs(value) <= envelope(t, d, radius, error) for t, value in enumerate(sequence))
    if radius < 1:
        factor = min((1 - radius)**(-d), d * (1 - radius)**(1 - d))
        assert max(map(abs, sequence)) <= error * (1 + radius)**d * factor

for n in (20, 80, 200):
    slow = 1 - F(1, n)
    def gap(t):
        return (slow**t - slow**(2*t)) / 2
    assert all(gap(t) <= F(t, 2*n) for t in range(7))
    assert gap(n) > F(1, 10)
    print("n", n, "sixth gap", float(gap(6)), "gap at n", float(gap(n)))

print("Five rational recurrence families and three positive stochastic pairs verified.")
~~~
