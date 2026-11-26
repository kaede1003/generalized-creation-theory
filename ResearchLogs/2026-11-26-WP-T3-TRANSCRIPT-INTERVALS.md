# 目标 3 · 有限记录区间的精确普通路径界

从 `51703c6` 接续。T142 的普通路径界用到完整记录两臂分布。实际校准只能给出有覆盖保证的概率区间，不能把分类器低准确率当成路径信息上界。本包在两臂均归一化时求总变差以及独立例外的精确允许范围。[普通路径重叠界](2026-11-26-WP-T3-TRANSCRIPT-OVERLAP.md) · [连续送达](2026-11-26-WP-T3-SEQUENTIAL-TRANSCRIPT.md)

## 事件极值

先冻结有限记录类别及各组目标权重。第 \(z\) 臂各格的真实概率有同时有效的区间 \([l_z,u_z]\)，且和为 1。若区间有效且 \(\sum l_z\le1\le\sum u_z\)，该臂可行。对任意类别集合 \(A\)，事件率的最紧上下界是
\[
L_z(A)=\max(l_z(A),1-u_z(A^c)),\qquad
U_z(A)=\min(u_z(A),1-l_z(A^c)).
\]
给全体格先配下界，再优先装满 \(A\) 或补集，即可达到上界或下界。

对规范化的两个分布，总变差是所有 \(p_1(A)-p_0(A)\) 的最大值。因此两臂区间允许的最大总变差为 \(\max_A[U_1(A)-L_0(A)]\)。其中最小总变差为 \(\max_A[L_1(A)-U_0(A)]\)。后一式可用极小极大交换来证明。把指示函数放宽为 \(f\in[0,1]^m\)，对固定两臂的最大值仍由指示函数取得。对固定 \(f\)，在归一化盒内顺序填充。最小化 \(p_1f-p_0f\) 时， \(p_1\) 按低值优先、\(p_0\) 按高值优先。它们同时达到 \(f\) 所有嵌套上水平集的 \(L_1,U_0\)。将 \(f\) 写作上水平集指示函数的积分即得上界，取单一最优事件达界。最小值展开后也等于以下四项的最大值

\[
\sum_i(l_{1i}-u_{0i})_+,\quad
\sum_i(l_{0i}-u_{1i})_+,\quad
\sum_i\max(l_{0i},l_{1i})-1,\quad
1-\sum_i\min(u_{0i},u_{1i}).
\]

若每臂正常部分共用响应，仅知两臂各自可有至多 \(e_0,e_1\) 例外，允许的最大输出差为
\[
1-\min_A\{[1-U_1(A)-e_1]_+ +[L_0(A)-e_0]_+\}.
\]
由前包固定 \(A\) 的例外公式，第一臂事件率越小、第二臂越大最有利，因此各自取其同时可达的事件极值。最大界对二元结果和上述信息来说可达。例外上界约束允许的输出机制，完整记录的物理总变差本身仍按原始全体分布计算。

## 统计使用范围和见证

三个格中，令两臂下界为 \((2/5,2/5,0)\)、\((0,2/5,2/5)\)，所有上界都为 1。逐格区间都重叠，但三格共同下界合计 \(6/5\)，所以真实分布不可能相同。最少与最多总变差分别为 \(1/5,3/5\)。两臂各有 \(1/10\) 例外上界时，精确允许输出差为 \(7/10\)，粗略把两例外加到总变差上会得 \(4/5\)。

若有限格区间以同时概率 \(1-\alpha\) 覆盖两臂真实概率，输出的总变差范围也有该覆盖。检验应让已校准输出差的绝对值下界、两臂完整记录区间及例外上界同时有效，再比较。资料需有完整分配、真实收到的每路记录、固定并可覆盖的新类别、以及适合原本随机化或独立单元的概率误差界。用同一人的重复记录时，不能直接把行数当成独立次数。只提供某个解码器的低准确率或某个投影的总变差，无法保证完整记录的上界。

## 工具与复算

`scripts/check_transcript_tv.py` 以有理数处理连续概率区间。最大值枚举有限类别集合，适用于类别量可枚举的接口。若研究问题用的是两种不同分母的整数格点，最小总变差应另加整型约束；概率置信区间通常是连续的。同整数分母下可用最小费用配对流匹配两臂计数，相同类别费用 0、不同类别费用 1，故有整型最小解。

~~~bash
printf '%s\n' '[[["2/5","2/5",0],[1,1,1]],[[0,"2/5","2/5"],[1,1,1]]]' |
  python3 -E scripts/check_transcript_tv.py --exceptions 1/10 1/10
~~~

把下段存为 `verify_transcript_boxes.py`，从仓库根目录执行。它独立枚举 120 组同整数分母的全体分布及例外剩余行，验证三个输出。另核验命令行合法及不合法区间输入。这里是可执行的数学校准，真实路径的完整性仍需另有证据。

~~~python
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_transcript_tv import transcript_bounds


def realizations(count_box, total):
    lower, upper = count_box
    return [row for row in product(*(range(a, b + 1) for a, b in zip(lower, upper)))
            if sum(row) == total]


def clean_rows(laws, cap, total):
    surviving = set()
    for law in laws:
        surviving.update(row for row in product(*(range(count + 1) for count in law))
                         if sum(row) >= total - cap)
    return surviving


rng = Random(145)
count = 0
for width in (2, 3, 4):
    for _ in range(40):
        boxes = []
        for _ in range(2):
            anchor = [0] * width
            for _ in range(4):
                anchor[rng.randrange(width)] += 1
            boxes.append(([rng.randint(0, n) for n in anchor],
                          [rng.randint(n, 4) for n in anchor]))
        laws0, laws1 = (realizations(box, 4) for box in boxes)
        variations = [F(sum(abs(a - b) for a, b in zip(p, q)), 8) for p in laws0 for q in laws1]
        caps = (rng.randint(0, 2), rng.randint(0, 2))
        sub0, sub1 = clean_rows(laws0, caps[0], 4), clean_rows(laws1, caps[1], 4)
        gap = 1 - min(F(sum(min(a, b) for a, b in zip(p, q)), 4) for p in sub0 for q in sub1)
        computed = transcript_bounds([[[F(n, 4) for n in row] for row in box] for box in boxes],
                                     tuple(F(n, 4) for n in caps))
        assert computed == {
            "minimum_total_variation": min(variations),
            "maximum_total_variation": max(variations),
            "maximum_output_gap_with_exceptions": gap,
        }
        count += 1
assert count == 120

boxes = [([F(2, 5), F(2, 5), 0], [1, 1, 1]), ([0, F(2, 5), F(2, 5)], [1, 1, 1])]
assert transcript_bounds(boxes, (F(1, 10), F(1, 10))) == {
    "minimum_total_variation": F(1, 5),
    "maximum_total_variation": F(3, 5),
    "maximum_output_gap_with_exceptions": F(7, 10),
}
print("120 independently enumerated probability boxes and the normalization witness passed.")
~~~
