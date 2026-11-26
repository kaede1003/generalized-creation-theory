# 目标 3 · 同一实际中介值的独立写入路线

从 `6f0c02c` 接续。在可独立核验中介实际取值的设计中，同一个值由两条写入路线达到，可直接检验路线是否经中介以外的方式影响输出。Tracer 已能复算一个物理量的读数与参照对，本包明确需要另行记录的控制条件和结果。以下是设计的数学界。[前一装置校准](2026-11-26-WP-T3-TRACER-INSTRUMENT-CALIBRATION.md)

## 限定解释与预测

每个臂 \((r,m)\) 对应路线 \(r\) 和已锁定的实际中介值 \(m\)。随机分配允许的臂，固定低层背景和观测时限，用独立传感器记录实际中介到达以及保持时间。输出类别集合 \(Y\) 有限，已知同总体的各臂输出律 \(p_{r,m}(y)\)。下面先讨论每个臂都到达指定值的数学情形。实际实验应保留全部失败记录，用独立上界计入例外，或按实际值联合分析。

纯中介 H 要求干净试次满足 \(Y_{r,m}=f_t(m)\)，允许不同实际值产生不一样的输出。同层不敏感 S 要求干净试次不随路线或目标中介改变输出。前者可由同一实际值下的不同输出率检验，后者由所有已独立隔离的写入组的差异检验。若两条路线都通过同值检验，只得到该范围内路线不变的相容性。物理层级的分类仍依赖独立的物理操作和旁路监测。

## 两类解释的精确锐界

定义 \(a_m(y)=\min_r p_{r,m}(y)\)、\(W_m=\sum_y a_m(y)\)，最小值只取本实验中达到该实际值的路线。H 的最少例外率是

\[
e_H^*=1-\min_m W_m.
\]

在任何联结中，同值各路线都输出 \(y\) 的干净质量至多为 \(a_m(y)\)。所以干净质量不能超过任何 \(W_m\)。令 \(W=\min_m W_m\)。若 \(W>0\)，在拟分配的干净质量 \(W\) 内，用独立坐标按 \(a_m(y)/W_m\) 抽取函数在每个 \(m\) 的输出。每个路线臂由该函数赋值，使用的边缘质量至多为 \(a_m(y)\)，余下边缘非负且总质量皆为 \(1-W\)。将所余各臂的概率归一化联结，再乘回所余质量，得到完整联结。若剩余为零略过此步。若 \(W=0\)，任意联结都受必要界约束而至少有质量 1 的例外。未实际试验的中介值不参与最小值。相同构造用一个共同输出即可得到

\[
e_S^*=1-\sum_y\min_{r,m}p_{r,m}(y).
\]

二值输出时，\(e_H^*\) 是同值各路线输出率极差的最大值，\(e_S^*\) 是所有臂输出率的极差。若每个值只有一条路线，H 自动通过，无法用同值反驳；若只有一个实际中介值，H 与 S 的限制相同。三值以上输出中，逐两路线有重叠也不能代替全部路线共有质量。例如三个路线在 \(\{0,1\},\{1,2\},\{0,2\}\) 各均匀分布，每对有一半共同质量，三路共同质量为零。

## 可执行对照

计划的四臂由两路线和两个已独立核验的实际中介值构成。例外上界必须事前独立校准，包括写入失败、旁路作用和测量误差。对二值输出，以下两组概率各有同一组间总极差，路线内约束不同。

| 算例 | 中介值 0 的两路线输出率 | 中介值 1 的两路线输出率 | \(e_H^*\) | \(e_S^*\) |
| --- | --- | --- | --- | --- |
| 同值路线相容 | \(1/4,1/4\) | \(3/4,3/4\) | \(0\) | \(1/2\) |
| 同值存在路线差 | \(1/4,1/2\) | \(1/2,3/4\) | \(1/4\) | \(1/2\) |

若事前例外上界为 \(1/8\)，第一行只有纯中介 H 相容，第二行两类解释均被排除。真实试验要用联合有效的抽样界及独立例外监测，两个数值行只是设计验证。

要进入普通装置验证，最少需要完整分配号和时间、两组独立路线、两值均有的设值与读取、校准真值及保持时限、低层背景、匹配假操作或旁路监测、以及晚于实际状态的独立输出读数。若路线只改变记录读法，应当归入前一份测量校准。若资料只有命令设值，不能直接使用本包的钳位假设，继续核对实际值联合格。筛选正在按这个新增条件进行。

## 复算

把下段存为 `route-check.py`。用 SciPy 1.17.0 运行 `python3 -E /path/to/route-check.py`。独立全联结线性规划核验两类公式，覆盖 24 组二值和三值输出、每个值两条或三条路线的样本。独立数学复核确认了共同质量构造、单一路线退化和多值输出边界。现实材料另行登记。

~~~python
from fractions import Fraction as F
from itertools import product
from random import Random

from scipy.optimize import linprog


def block_exception(block):
    return 1 - sum(min(column) for column in zip(*block))


def exact_scores(blocks):
    return max(map(block_exception, blocks)), block_exception(sum(blocks, []))


def full_coupling(blocks, groupwise):
    laws = sum(blocks, [])
    groups = [z for z, block in enumerate(blocks) for _ in block]
    values = range(len(laws[0]))
    atoms = tuple(product(values, repeat=len(laws)))
    cost = [
        any(outcomes[i] != outcomes[j]
            for i in range(len(laws)) for j in range(i)
            if not groupwise or groups[i] == groups[j])
        for outcomes in atoms
    ]
    equality = [[int(atom[i] == y) for atom in atoms]
                for i in range(len(laws)) for y in values]
    targets = [float(p) for law in laws for p in law]
    result = linprog(cost, A_eq=equality, b_eq=targets, method="highs")
    assert result.success, result.message
    return result.fun


def binary(probabilities):
    return [[(1 - p, p) for p in block] for block in probabilities]

clean_return = binary([(F(1, 4), F(1, 4)), (F(3, 4), F(3, 4))])
route_bypass = binary([(F(1, 4), F(1, 2)), (F(1, 2), F(3, 4))])
assert exact_scores(clean_return) == (0, F(1, 2))
assert exact_scores(route_bypass) == (F(1, 4), F(1, 2))
print("Isolated return:", exact_scores(clean_return))
print("Route-sensitive example:", exact_scores(route_bypass))

rng = Random(139)
for values in (2, 3):
    for _ in range(12):
        blocks = []
        for route_count in (2, 3):
            block = []
            for _ in range(route_count):
                counts = [0] * values
                for _ in range(8):
                    counts[rng.randrange(values)] += 1
                block.append(tuple(F(n, 8) for n in counts))
            blocks.append(block)
        expected_h, expected_s = exact_scores(blocks)
        assert abs(float(expected_h) - full_coupling(blocks, True)) < 1e-9
        assert abs(float(expected_s) - full_coupling(blocks, False)) < 1e-9
print("24 finite-output tables: both exact formulas agree with independent full coupling LP.")
~~~
