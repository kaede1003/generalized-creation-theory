# 术数材料与观测可辨识性初步调查

以 `9a5ce5f` 的数学研究基线为参照。问题是六爻、奇门遁甲、梅花易数和西方本命占星的输入与表征规则，能给广义创世理论提供哪些可计算的约束、反例或竞争模型。本次读了可取得的固定版本及一份双盲研究预印本，并复算传本规则和有限概率对照。[原有观测框架](../docs/SNAPSHOT_BRANCHING.md) · [研究章程](../RESEARCH_CHARTER.md)

## 四种方法可提取的结构

| 方法 | 核对过的输入和表征 | 对 GCT 的具体问题 |
| --- | --- | --- |
| 六爻纳甲 | 《增删卜易》卷一的一种程序是摇三钱六次，自下而上记录阴阳和动变，再按内外卦和爻位配干支、世应和六亲。日月与问事背景另参与判断。《京氏易传》有对应的传统干支配置记载。 | 将问事背景、投掷结果和解读分别记录，可以比较独立随机输入、背景代理与额外信号对预测的不同作用。[《增删卜易》卷一摇法](https://github.com/maiernte/gitbook_zengshan/blob/80984bbe27c9e4bf6624089897e16a0787ec818b/chapter1/README.md#L45-L59) · [卷一配置规则](https://github.com/maiernte/gitbook_zengshan/blob/80984bbe27c9e4bf6624089897e16a0787ec818b/chapter1/README.md#L293-L347) · [《京氏易传》卷下](https://github.com/kanripo/KR3g0030/blob/42da545025dbfb453cc7503a5e9793d3a3a09377/KR3g0030_003.txt#L32-L36) |
| 奇门遁甲 | 文渊阁四库本《遁甲演义》卷三给出八方和九宫，以及九星、八门等不同符号配置。所读时家规则先以节气、日干支定阴阳遁和局，再按时干、时支布直符与直使，随后判读。 | 可建模为同一历法输入的一组联合读出。若目标被主张可由盘面恢复，需检验所有同盘输入下目标是否一致。不同排局规则要各自固定。[九宫及方位](https://github.com/kanripo/KR3g0048/blob/e26b129b0c57f5cb7f3efcc1e36bcb7922f02c39/KR3g0048_003.txt#L571-L599) · [排局规则](https://github.com/kanripo/KR3g0048/blob/e26b129b0c57f5cb7f3efcc1e36bcb7922f02c39/KR3g0048_003.txt#L602-L629) |
| 梅花易数 | 所读传本卷一的年月日起卦，用年支数、月、日和时支数计算上下卦及动爻。书中也取现场外应。转录的署名按传本记录，底本来源仍需核。 | 时间编码的碰撞和联合约束可以精确计算。外应则须先规定什么观察事件、哪个时点可以进入输入，方能检验它是否提供额外信息。[《梅花易数》传本文本，UTF-16](https://raw.githubusercontent.com/kentang2017/shushubook/53516cbc9152c10c0b828b42c92abb6f6b211bdb/%E5%8D%A0%E5%8D%9C/%E6%A2%85%E8%8A%B1%E6%98%93%E6%95%B0-%E5%AE%8B-%E9%82%B5%E9%9B%8D.txt) |
| 西方本命占星 | 托勒密《四书》第三卷讨论出生时刻、当地的黄道上升度与行星配置。所读现代双盲实验将出生日期、时间、地点作为本命盘的输入，宫位和相位属于指定规则。 | 可将本命盘作为时间地点和星历的派生读出。测定增益时，应控制出生季节、地点、世代以及其他可见背景，并记录排盘约定和解读规则。[《四书》第三卷](https://github.com/GITenberg/Ptolemy-s-Tetrabiblos-b-or-Quadripartite-being-four-books-of-the-influence-of-the-stars-with-__70850/blob/886ade07af4711c631fce21da7da806bb0b9df0e/70850-0.txt#L4774) · [Carlson 作者预印本副本](https://raw.githubusercontent.com/AyurAstro/debunkcarlson/0260a654d4e103ea99434deda17ee2e650a71607/double-blind_test_of_astrology_-_shawn_carlson.pdf) |

Carlson 预印本的表 2 中，占星师用本命盘在三份加州人格量表里做首选匹配，命中 `40/116`，约 `34.5%`，接近 `1/3` 的机会基线，低于该协议事前预期的 `50%`。另一项让受试者认出自己描述的测试，因人格量表的自认对照也未显示可辨识结果，结论不确定。本次阅读的是作者预印本的固定公开副本，结论限于该任务。Helgertz 与 Scott 的瑞典登记资料研究涉及星座配对与婚姻、离婚，本轮直接访问其全文遇到限制，保留为书目线索。已读中文材料用于核对方法，经验验证还需要能复核的前瞻预测、对照和结果记录。[Carlson 出版 DOI](https://doi.org/10.1038/318419a0) · [瑞典登记资料研究 DOI](https://doi.org/10.1186/s41118-020-00103-5)

## 一个可复算的时间读出反例

令 `s=y+m+d`，其中 `y` 为年支数，`m,d` 为农历月和日，`h` 为时支数。固定该版本的历法和排盘后，三个读出是 `r₈(s)`、`r₈(s+h)`、`r₆(s+h)`。卦序为乾、兑、离、震、巽、坎、艮、坤。模八余零取坤。复算约定模六余零取六，以下指定例子的模六余数均非零。卷一观梅例取 `(y,m,d,h)=(5,12,17,9)`，计算得 `(2,3,1)`，与传本相符。

固定年支数 `5`、农历十二月和时支数 `9`，初二与廿六的读出都为 `(3,4,4)`，即上离、下震、四爻动。原因是日期相差 `24`，是八和六的公倍数。用这三个坐标无法辨识确切日期。下卦编号和动爻编号也必同奇偶，因为二者来自同一总和对两个偶数取余。把两项各自可实现的值任意拼接，便可得到无共同输入的读数组合。这是既有读取纤维与多尺度相容问题的具体实例。指定日期可作为额外读出显式加入。此计算只涉及所选算式、所列坐标和规定输入，不涉及实际事件发生率。[读出纤维判据](../GCT/Hierarchy/ObservationOrder.lean) · [快照相容](../GCT/Branching/SnapshotInitialization.lean)

## 从符号准确率转向背景之外的预测信息

设 `C` 为事先记录的问事背景、时间地点及可见线索，`Z` 为按固定方法得到的符号或实测读数，`Y∈{0,1}` 为事前定义的目标。预测给出概率 `p`，按 Brier 平方损失 `(Y−p)^2` 评分。令 `p_C=P(Y=1|C)`，`p_{CZ}=P(Y=1|C,Z)`，并以 `R(C)` 和 `R(C,Z)` 表示各自最优的平均损失。全期望下有

\[
R(C)-R(C,Z)=\mathbb E\big[(p_{CZ}-p_C)^2\big].
\]

把 `Y−p_C` 展开为 `(Y−p_{CZ})+(p_{CZ}−p_C)`。交叉项对 `(C,Z)` 取条件期望为零，得到等式。有限表只需核对正质量单元。增益为零恰在各正质量单元的后验概率都保持不变。若 `Z=f(C)`，或 `Z=f(C,R)` 且给定 `C` 后随机输入 `R` 与 `Y` 独立，增益为零。若有限的预测器更善于使用压缩后的 `Z`，仍可能出现相对该预测器的提升。可另设同资料、同计算预算的预测对照，测量这种特征表达带来的实际收益。[条件熵与判别风险台账](../THEOREM_REGISTER.md)

| 合成对照 | 无读出 | 仅背景 `C` | 仅符号 `Z` | 联合 `C,Z` | 加符号后的条件增益 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 背景代理 | 1/4 | 3/16 | 15/64 | 3/16 | 0 |
| 联合信号 | 1/4 | 1/4 | 1/4 | 3/16 | 1/16 |
| 只改置信度 | 1/4 | 3/16 | 15/64 | 11/64 | 1/64 |

第一行中，公平背景位分别被两次独立的 `1/4` 噪声翻转，得到目标和符号。省略背景时符号表面有 `1/64` 的增益，加入背景后归零。第二行中，两个独立公平位的异或值再以 `1/4` 概率翻转成为目标。单读任一个位都没有增益，联合时出现 `1/16` 的增益。第三行把四个等概率联合读数格的目标概率设为 `1/8,3/8,5/8,7/8`。加入符号后，是非分类的最优误判率仍为 `1/4`，概率评分却改善。现有 T029–T031 给出条件熵的细化界和等号条件，T104–T105 处理最优误判的读出损失。加入背景条件和精确概率评分，可将已有共同原因、联合读出等对照接到同一个可比较的量。这里的增益等式是纸面推导，算例用精确有理数验证。[定理台账](../THEOREM_REGISTER.md) · [共同因素与干预对照](../Examples/ChannelConfounding.lean)

## 可以改变的假设及判别条件

把「符号由底层生成规律决定」换成更小的候选命题。给定事先锁定的背景 `C`，指定读出 `Z` 能使同一目标的预测损失降低至少事前规定的 `δ>0`。一种正结果可以来自背景遗漏，另一种可以来自与背景联合才有用的额外测量。两者在上文对照中给出不同后验。数学扩展可先把这个条件增益等式接入有限读出，再结合既有跨层相容准则检验多个指定读出能否共用同一个源态模型。[共同读出与转移](../GCT/Branching/ControlledObservationCoupling.lean)

如进入经验测试，先选一个客观且无利害后果的二元目标，锁定取象或排盘规则、解读者可见的背景、样本纳入条件、概率评分、独立留出集和最小效应 `δ`。比较「只用背景」和「背景加指定读出」，同时屏蔽结果、保留全部事前登记试次、核对解释者能否接触背景之外的线索。对独立随机输入可安排随机读出对照。对由背景确定的盘面，可比较相同资料下不同特征表达的预测表现。若对照通过且误差区间排除预定增益，停止该操作化版本。若出现稳定增益，仍须比较普通背景、未记录线索、选择偏差和候选跨层机制对独立干预的不同预测。只事后保留符号与目标相符的试次，会让原先独立的两位看起来能完美预测。[机制竞争与预定排除](2026-11-25-WP-P1-MECHANISM-COMPARISON.md) · [经验边界](../docs/APPLICATION_CATALOG.md)

## 精确复算

把下方 Python 输入交给 `python3 -E`。脚本复算观梅编码、日期碰撞，并核对三张概率表和独立复算的平方差恒等式。

```python
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

bits = (0, 1)
fair = F(1, 2)
error = (F(3, 4), F(1, 4))


def groups(table, keys):
    result = defaultdict(lambda: [F(0), F(0)])
    for (context, mark, target), mass in table:
        record = (context, mark)
        result[tuple(record[index] for index in keys)][target] += mass
    assert sum(sum(masses) for masses in result.values()) == 1
    return result


def risk(table, keys):
    return sum(no * yes / (no + yes) for no, yes in groups(table, keys).values())


def classification_risk(table, keys):
    return sum(min(no, yes) for no, yes in groups(table, keys).values())


def conditional_gain(table):
    context_law = groups(table, (0,))
    fine_law = groups(table, (0, 1))
    gain = F(0)
    for (context, _), (no, yes) in fine_law.items():
        context_no, context_yes = context_law[(context,)]
        posterior = yes / (no + yes)
        prior = context_yes / (context_no + context_yes)
        gain += (no + yes) * (posterior - prior) ** 2
    assert gain == risk(table, (0,)) - risk(table, (0, 1))
    return gain


proxy = [((c, c ^ mark_error, c ^ target_error), fair * error[mark_error] * error[target_error])
         for c, mark_error, target_error in product(bits, repeat=3)]
interaction = [((c, z, c ^ z ^ target_error), fair**2 * error[target_error])
               for c, z, target_error in product(bits, repeat=3)]
calibration = []
for (context, mark), posterior in zip(product(bits, repeat=2), map(F, ('1/8', '3/8', '5/8', '7/8'))):
    calibration += [((context, mark, 0), (1 - posterior) / 4),
                    ((context, mark, 1), posterior / 4)]

assert [risk(proxy, key) for key in ((), (0,), (1,), (0, 1))] == list(map(F, ('1/4', '3/16', '15/64', '3/16')))
assert [risk(interaction, key) for key in ((), (0,), (1,), (0, 1))] == list(map(F, ('1/4', '1/4', '1/4', '3/16')))
assert risk(calibration, (0,)) == F(3, 16) and risk(calibration, (0, 1)) == F(11, 64)
assert classification_risk(calibration, (0,)) == classification_risk(calibration, (0, 1)) == F(1, 4)
assert [conditional_gain(table) for table in (proxy, interaction, calibration)] == [F(0), F(1, 16), F(1, 64)]
for name, table in (('proxy', proxy), ('interaction', interaction), ('calibration', calibration)):
    print(name, 'risk:', ', '.join(str(risk(table, key)) for key in ((), (0,), (1,), (0, 1))),
          'gain given context:', str(conditional_gain(table)))


def chart(year_branch, month, day, hour_branch):
    partial = year_branch + month + day
    return (1 + (partial - 1) % 8,
            1 + (partial + hour_branch - 1) % 8,
            1 + (partial + hour_branch - 1) % 6)


assert chart(5, 12, 17, 9) == (2, 3, 1)
assert chart(5, 12, 2, 9) == chart(5, 12, 26, 9) == (3, 4, 4)
for year, month, day, hour in product(range(1, 13), range(1, 13), range(1, 31), range(1, 13)):
    _, lower, moving = chart(year, month, day, hour)
    assert lower % 2 == moving % 2
print('Original example, day collision and lower/moving parity passed.')
```

本次从日志提取并实际运行了上述完整输入，SHA-256 为 `7807439ac84a867060fd6eb7b953702e9e3b7a3f640da0bd2145a47917271ba3`。三组风险和三个盘码性质的断言通过。轻量子代理另外复算了两日碰撞、传本观梅例和三组风险数值。日志的九个本地链接与八个公开镜像链接通过核对。
