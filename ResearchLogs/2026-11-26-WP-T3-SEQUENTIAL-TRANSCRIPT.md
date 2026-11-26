# 目标 3 · 多次普通送达的联合预算和公开方案核查

从 `c8f958a` 接续。完整的普通路径可能在多个时点送达。逐次记录没有边缘差，联合仍可能区分路线。以下给出当逐次误差按相同已到达的前序记录校准时，完整普通接口最多能带入多少信息。再核查两个公开顺序随机方案的实际对照口径。[普通接口的两臂界](2026-11-26-WP-T3-TRANSCRIPT-OVERLAP.md) · [同期新鲜参照](2026-11-26-WP-T3-FRESH-BASELINE-ANCHOR.md)

## 逐次条件校准

固定分配前背景。设 \(P_z^{(k)}\) 是第 \(k\) 次送达完成后的全前序记录分布。在所有两臂都有质量的同一前序 \(h\) 上，独立核验下一记录的两条件分布总变差不超过 \(\epsilon_k(h)\)。这只是校准联合记录的条件分解。用分配后的中介标签比较因果结果另需控制选择。

令第 \(k\) 步重叠质量为
\[
 S_k=\sum_h\min(P_0^{(k)}(h),P_1^{(k)}(h)).
\]
对前序两臂质量 \(a,b\)，下一格条件概率 \(c,d\)，有 \(\min(ac,bd)\ge\min(a,b)\min(c,d)\)。逐格相加得到
\[
 S_k\ge S_{k-1}-\sum_h
              \min(P_0^{(k-1)}(h),P_1^{(k-1)}(h))\,\epsilon_k(h).
\]
未共同到达的前序未贡献重叠，不需要猜测其另一臂的条件律。若每步有对所有共同前序有效的统一界 \(\epsilon_k\)，\(S_0=1\)，因而
\[
 D_{\rm TV}(P_0^{(n)},P_1^{(n)})\le1-\prod_{k=1}^n(1-\epsilon_k).
\]
锐性取一个尚未暴露路线的共同前序。在它上面第 \(k\) 步以 \(\epsilon_k\) 概率发送路线专属记号，其余发送相同记号。沿途已经分离的前序不会再次重叠，最终共同前序质量恰为该乘积。可用二元输出读取是否收到了某一路线的记号，达到目标 3 中共同核的差额。两步统一上界均为 \(1/4\) 时，联合界为 \(7/16\)。

逐时无条件边缘相等不能代替这个前提。令第一步发送独立公平位 \(U\)，第二步发送 \(U\mathbin{\rm xor}Z\)。各步边缘两臂一致，给定第一步后第二步实际上有单位总变差。接收端用两次消息恢复路线。若只核验隔离后的正常部分，另用独立例外界处理被旁路或漏测的试次；同一接口还须满足已声明输出机制的响应校准。

## 两个公开方案的实际口径

MBRIDGE MRT 的固定代码可核查邀请和提醒。邀请表首先筛选真实的 `Invite` 事件；数据合并把 `No Charity` 与 `No Product` 改成 `none`，即发出邀请时没有这两类奖励。代码用邀请分配和调查开始时间构造 47 小时结果窗口。这个 `none` 字段没有建立无前置写入组，仍需核查实际消息是否送达。发布说明要求研究数据共享协议及由负责人提供文件，公共代码缺完整分配分母、实际路由及后续读出的原始表。本轮固定提交 `4b952232e7d7aef55138444ff09003bcc8d9d458`，只下载并复核代码语义。这次准入止于代码语义，需另查同期无前置消息的真实分配记录。[邀请筛选](https://github.com/jamieyap/mbridge-randomized-trial/blob/4b952232e7d7aef55138444ff09003bcc8d9d458/construct-mrt-dataset/get-invites.R#L60-L76) · [奖励重标](https://github.com/jamieyap/mbridge-randomized-trial/blob/4b952232e7d7aef55138444ff09003bcc8d9d458/construct-mrt-dataset/merge-data.R#L31-L46) · [时间窗口](https://github.com/jamieyap/mbridge-randomized-trial/blob/4b952232e7d7aef55138444ff09003bcc8d9d458/construct-mrt-dataset/construct-primary-outcome.R#L101-L114) · [资料开放条件](https://github.com/jamieyap/mbridge-randomized-trial/blob/4b952232e7d7aef55138444ff09003bcc8d9d458/README.md#data-sharing)

HeartStepsV2 作者仓库固定提交 `08ce7bffd7320d3e1af111c337a37950547162e9`，本次核查的树中未发现决策分配及实际发送日志。公开 `data_mimicHeartSteps` 文档明确表示它为仿真数据。两份方案都未提供可直接复算的新鲜对照，因而没有经验因果数值。下一项采集要求是在同一记录中同时有完整分配、实际未发送组、顺序、接收前序、同步中介及独立结局记录。[HeartStepsV2 作者代码](https://github.com/StatisticalReinforcementLearningLab/HeartStepsV2/tree/08ce7bffd7320d3e1af111c337a37950547162e9) · [合成示例说明](https://github.com/cran/MRTAnalysis/blob/ca29864ce922a282faba351a1479a278c6269984/man/data_mimicHeartSteps.Rd)

## 可复验检查

保存以下两段为 `verify_sequential_transcript.py` 与 `verify_invite_protocol.py`。第一段核对 729 张合成表、三个锐性序列及条件与边缘的区别。第二段固定下载实际发布的代码，核验邀请筛选、奖励重标、计时端点和资料开放条件。两者分别是数学复算与资料准入。

~~~bash
python3 -E verify_sequential_transcript.py
curl -fLsS 'https://codeload.github.com/jamieyap/mbridge-randomized-trial/zip/4b952232e7d7aef55138444ff09003bcc8d9d458' -o mbridge-code.zip
python3 -E verify_invite_protocol.py mbridge-code.zip
~~~

~~~python
from fractions import Fraction as F
from itertools import product
from math import prod


def variation(left, right):
    return sum(abs(p - q) for p, q in zip(left, right)) / 2


def joint(first, second):
    return ((1 - first) * (1 - second[0]), (1 - first) * second[0],
            first * (1 - second[1]), first * second[1])


grid = (F(0), F(1, 2), F(1))
for p, q, p0, p1, q0, q1 in product(grid, repeat=6):
    epsilon_first = abs(p - q)
    epsilon_next = max(
        ([abs(p0 - q0)] if p < 1 and q < 1 else []) +
        ([abs(p1 - q1)] if p > 0 and q > 0 else []), default=0
    )
    assert variation(joint(p, (p0, p1)), joint(q, (q0, q1))) <= 1 - (
        (1 - epsilon_first) * (1 - epsilon_next)
    )

for epsilons in ((F(1, 4), F(1, 4)), (F(1, 3), F(1, 6), F(1, 2)), (F(0), F(1))):
    left, right = {(): F(1)}, {(): F(1)}
    for epsilon in epsilons:
        def extend(law, symbol):
            next_law = {}
            for prefix, mass in law.items():
                if any(part for part in prefix):
                    next_law[prefix + (0,)] = mass
                else:
                    next_law[prefix + (0,)] = mass * (1 - epsilon)
                    next_law[prefix + (symbol,)] = mass * epsilon
            return next_law
        left, right = extend(left, 1), extend(right, 2)
    shared = sum(min(left.get(h, 0), right.get(h, 0)) for h in left.keys() | right.keys())
    assert shared == prod(1 - epsilon for epsilon in epsilons)
assert 1 - (1 - F(1, 4)) ** 2 == F(7, 16)
assert variation(joint(F(1, 2), (0, 1)), joint(F(1, 2), (1, 0))) == 1
print("729 conditional tables, three sharp sequences and parity leakage verified.")
~~~

~~~python
from hashlib import sha256
from zipfile import ZipFile
import sys

with ZipFile(sys.argv[1]) as archive:
    def read(tail):
        name, = [path for path in archive.namelist() if path.endswith(tail)]
        payload = archive.read(name)
        print(tail, sha256(payload).hexdigest())
        return payload.decode("utf-8")

    invites = read("/construct-mrt-dataset/get-invites.R")
    merge = read("/construct-mrt-dataset/merge-data.R")
    timing = read("/construct-mrt-dataset/construct-primary-outcome.R")
    guide = read("/README.md")
    assert 'filter(`Invite or Reminder` == "Invite")' in invites
    assert '"No Charity", "none"' in merge and '"No Product", "none"' in merge
    assert "mutate(Y_delta47" in timing and "proportion_responded_within47hours" in timing
    assert "data sharing agreement" in guide and "available by request from the PI" in guide
print('Only protocol code and access requirements were audited.')
~~~
