# WP-E1 公开预测资料与条件评分的适用范围

从 `2869139` 接续。WP-C1 给定背景的平方风险等式比较的是联合概率律。本轮核查三份实测资料各自能提供哪些计数、读出和对照，另核对用同一批数据拟合并评分会怎样改变观察到的增益。[研究设计](../docs/superpowers/specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-c1-给定背景的条件预测增益) · [全球资料索引](2026-11-25-GLOBAL-TRADITIONS-EVIDENCE.md)

## 法国运动员占星档案的复算

公开转存目录把 `final3.zip` 的前 `1066` 条条目对应到 Benski 等人 1996 年法国复核研究的出版名录，后 `54` 条标为后续补充。文件字段说明把末两字节定义为已计算的火星区段，方法说明以区段 `1`、`4` 为比较对象。按固定提交下载原档，读到一个无表头、每行 `160` 字节的成员。前 `1066` 条有 `201` 条落在指定区段，约为 `18.8555%`。补充条目为 `8/54`。两份统计保留对应的入选范围。[档案版本与报告来历](https://github.com/tig12/g5/blob/bf0db345b58127a438121b74ebf4ad843243a573/docs/cfepp.html#L123-L152) · [样本边界](https://github.com/tig12/g5/blob/bf0db345b58127a438121b74ebf4ad843243a573/docs/cfepp.html#L409-L414) · [原档](https://raw.githubusercontent.com/tig12/g5/bf0db345b58127a438121b74ebf4ad843243a573/data/raw/cfepp/final3.zip) · [字段定义](https://github.com/tig12/g5/blob/bf0db345b58127a438121b74ebf4ad843243a573/src/commands/cfepp/final3/Final3.php#L85-L124) · [区段约定](https://github.com/tig12/g5/blob/bf0db345b58127a438121b74ebf4ad843243a573/docs/ertel-4391-sport.html#L915-L933)

这项复算估计的是入选冠军中指定区段的频率。若把「是否成为冠军」作为目标，档案中的目标取值受入选条件限制，给定出生背景与火星区段下的冠军概率需要比较出生样本、总体基率及相应的抽样条件。出生地点、时间和选样会影响基线区段分布。本轮登记档案计数及它的选样边界。原报告完整统计未能取得，文献原报的分子、基线和统计决策各自保留为待核项目。南亚 Narlikar 等人的占星检验仍只有书目线索，出版站点和查阅的公开替代入口未能取得正文。[比较档案及来源范围](https://github.com/tig12/g5/blob/bf0db345b58127a438121b74ebf4ad843243a573/docs/cfepp.html#L190-L218) · [Narlikar 出版线索](https://www.currentscience.ac.in/Volumes/96/05/0641.pdf)

## 从预测记录到可评分资料

| 资料 | 可直接核对的量 | 用于 WP-C1 的条件 |
| --- | --- | --- |
| Carlson 双盲人格匹配 | 表 2 首选命中 `40/116`。文中给匹配评级采用 `1–10`，图 3 和图 4 比较评级及命中率，报告首选的线性拟合斜率 `−0.01 ± 0.02`。 | 用总体计数对两个常数概率 `1/3` 和 `1/2` 评分，风险分别为 `59/261` 与 `1/4`。这是总体常数比较。按背景和评级估计条件增益还需联合单元或逐次记录。若要评价解读者的逐次概率预报，需要事先定义评级到概率的转换。[作者预印本，第 15–16 页、表 2、图 3–4](https://raw.githubusercontent.com/AyurAstro/debunkcarlson/0260a654d4e103ea99434deda17ee2e650a71607/double-blind_test_of_astrology_-_shawn_carlson.pdf) |
| Transparent Psi 随机位置猜测 | 已检查的公共脚本含猜测位置、目标位置、试次及参与者标识。此前按源筛选复算汇总 `18,876/37,836`。 | 若设目标为目标位置、读出为猜测位置，可以在事先规定背景及抽样单位后，拟合基线与添加猜测后的概率模型，再用独立数据评价。原记录提供选择，概率须由明确模型生成。重复试次的不确定性应按参与者或实验结构处理。本轮核对资料字段及适用范围。[作者字段说明](https://github.com/kekecsz/Transparent_psi_RR_materials/blob/b7439f424eb57583eda885b21d3152b2eddca73b/TPP_Statistical_analysis_script_FINAL.R#L38-L65) · [已有汇总复算](2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md#公开证据复核) |
| 法国运动员档案 | 已入选冠军中的火星区段频率，包含若干出生背景字段。 | 以该档划定观测量和筛选边界。冠军概率的条件评分需要同一来源定义下的对照出生记录或总体基线与选样模型。[字段与编码](https://github.com/tig12/g5/blob/bf0db345b58127a438121b74ebf4ad843243a573/docs/cfepp.html#L225-L342) |

同一个首选总计数可以对应不同的条件评分。仅用 `40/116` 作为约束，两个假想的 `58` 人单元可以分别命中 `20、20`，也可分别命中 `0、40`。按各自样本均值作最优概率预测，细分带来的风险下降分别是 `0` 和 `100/841`。这两个反事实数据表用于检验总体计数能辨识什么，图表里的实际评级信息仍依照原文解释。[既有条件增益推导](2026-11-25-DIVINATION-OBSERVATION-INQUIRY.md#从符号准确率转向背景之外的预测信息)

## 同一批数据拟合和评分的增益

先固定样本中每条记录的背景 \(C\) 和读出 \(Z\)。设在独立的二元结果模型下，同一背景格的所有试次都有相同的真概率 \(p_c\)。令 \(n_c\) 为该背景格样本数，\(n_{cz}\) 为各细格样本数，\(k_c\) 为非空细格数，\(N\) 为总数。用这批数据的各格样本均值拟合概率，再用同一批数据评分，记经验风险下降为 \(\widehat\Delta\)。其期望为

\[
\mathbb E[\widehat\Delta\mid (C_i,Z_i)_i]
 = \frac1N\sum_{c:n_c>0}p_c(1-p_c)(k_c-1).
\]

每格最佳经验平方风险为 \(\bar Y(1-\bar Y)\)。对背景格 \(c\)，总的经验增益乘 \(N\) 等于 \(\sum_z n_{cz}(\bar Y_{cz}-\bar Y_c)^2\)。把它写成以 \(p_c\) 为中心的细格平方和减粗格平方项。条件独立使每个非空格的加权方差为 \(p_c(1-p_c)\)，得上式。

若只有一个背景、两格各有两条独立公平记录，即使真实条件增益为零，经验增益的期望也是 `1/16`。枚举 `16` 种等概率结果，`6` 种经验增益为 `0`，`8` 种为 `1/16`，`2` 种为 `1/4`。这和既有带噪异或例子的真实增益恰好同一个数。经验对照因此应把拟合和验证分开，并事先规定分组。对重复参与者或看结果后才分组的资料，独立方差推导需要重新核对。此处完成纸面推导及有限枚举，通用 Lean 验收属于首包。[原有异或对照](2026-11-25-DIVINATION-OBSERVATION-INQUIRY.md#从符号准确率转向背景之外的预测信息)

## 复算输入

下载上文固定提交的 `final3.zip`。把以下代码保存到 Python 文件，以档案路径作为参数运行 `python3 -E`。输出只保留计数和风险。

```python
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys
from zipfile import ZipFile

archive_path = Path(sys.argv[1])
assert sha256(archive_path.read_bytes()).hexdigest() == \
    '4f45bed8792b38a5e5237dd64c380869681e065c30a87d3920e1e8c3444817df'
with ZipFile(archive_path) as archive:
    assert archive.namelist() == ['final3']
    rows = archive.read('final3').splitlines()
assert len(rows) == 1120 and all(len(row) == 160 for row in rows)
sectors = [int(row[158:160]) for row in rows]
assert set(sectors) == set(range(1, 13))
hits = [sum(sector in (1, 4) for sector in group) for group in (sectors[:1066], sectors[1066:])]
assert hits == [201, 8]
print('Archived cohort/supplement hits:', hits)


def risk(hits, trials):
    posterior = F(hits, trials)
    return posterior * (1 - posterior)


def fixed_score(prediction):
    return (40 * (1 - prediction) ** 2 + 76 * prediction ** 2) / 116


assert fixed_score(F(1, 3)) == F(59, 261)
assert fixed_score(F(1, 2)) == F(1, 4)
assert risk(40, 116) == risk(20, 58)
assert risk(40, 116) - (risk(0, 58) + risk(40, 58)) / 2 == F(100, 841)

histogram = Counter()
for outcomes in product((0, 1), repeat=4):
    refined = (risk(sum(outcomes[:2]), 2) + risk(sum(outcomes[2:]), 2)) / 2
    histogram[risk(sum(outcomes), 4) - refined] += 1
assert histogram == {F(0): 6, F(1, 16): 8, F(1, 4): 2}
mean_gain = sum(gain * count for gain, count in histogram.items()) / 16
assert mean_gain == F(1, 16)
print('Expected same-sample gain under independence:', mean_gain)
```

已从日志提取并实际运行输入，SHA-256 为 `793f98a483129b271ee175ccf6ccef33d191f4b6ccc03825b30b222d4db62337`。八个本地链接和六个公开镜像入口通过核对。资料子代理与主代理分别重算档案计数。独立审查复核了固定分组、条件独立和选样假设。
