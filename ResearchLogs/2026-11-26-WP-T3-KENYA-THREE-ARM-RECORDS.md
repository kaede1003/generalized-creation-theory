# 目标 3 · 三臂实测记录与缺失校准

从 `656b37c` 接续。选取此前未核查的 Haushofer 与 Shapiro 肯尼亚转账随机试验。目的是在通常明确的支付和调查流程中核验三臂分析、实际中介时序和完整分配分母。先固定三种分配、首次付款相对末次访谈的时点及屋顶二值结果，再查值。它提供同层记录的算法对照。该支付项目没有隔离跨层中介，也没有旁路校准。[缺失算法](2026-11-26-WP-T3-INTERVAL-EXCLUSION.md) · [论文 DOI](https://doi.org/10.1093/qje/qjw025) · [论文全文固定镜像](https://github.com/Ishikajj/advanced-econometrics-project/blob/86684f56b4e2602f8d5bba21054d3c1397c61267/Haushofer_Shapiro_UCT_QJE_2016.pdf)

## 预设口径与来源

保留全部 `treat=1` 的分配。按家庭号 `surveyid` 将两份受访者行合为一家，核查同一字段的非缺失值一致。用作者的互斥标签区分小额一次发、小额分月发、后续大额加付。程序登记的首次转账日期严格早于末次访谈记作 \(M=1\)，严格晚于记作 \(M=0\)。同日、缺时点或超出预设有效日期窗为未知。\(Y\) 是末次访谈记录的非茅草屋顶二值字段。按作者的失访分析代码，没有末次访谈日期的家庭保留分母，结果另标未知。[作者失访代码](https://github.com/brycewang-stanford/QJE2016-Cash-Transfers-Kenya/blob/f33efaeecf0d632c1eabf8efef78ba429d50f58c/Program/Do/UCT_Attrition_Analysis.do#L35-L39) · [作者时序代码](https://github.com/brycewang-stanford/QJE2016-Cash-Transfers-Kenya/blob/f33efaeecf0d632c1eabf8efef78ba429d50f58c/Program/Do/UCT_Timing_Graph.do#L9-L16)

作者的 Harvard Dataverse 入口返回 HTTP 403。通过固定的 Stata 数据镜像获得 9,768,958 字节，字节 SHA-256 为 `a48302f11d3376e76486328db0cf4d6eda05923b132520978092fced411d47b4`，其前缀与独立保存的归档摘要相符。下方脚本会自行检查完整摘要。[作者归档 DOI](https://doi.org/10.7910/DVN/M2GAZN) · [固定数据镜像](https://github.com/cooperrhindshaw28-prog/QSS-20-FinalP/blob/0544cae65cefe9c58c4ea7afc03a58a3226792d2/dataverse_files/UCT_FINAL_CLEAN.dta)

论文 §III.A.2–3 和图 I 给出两段随机分配。原定一次发 245 户，分月发 258 户。2012 年 1 月的加付抽签从处理组中选出 137 户，档案核对其中 52 户原定一次发、85 户原定分月发。前四个最靠近现场办公室的村庄先做户籍及基线调查，其余 56 村的调查顺序随机。档案的村庄字段是末次调查所在村，没有独立的 1 月资格集合、分层及分配概率。发布记录因此用于总体描述。更细分层内三种制度是否都有正分配概率仍无法审计。[两次分配和图 I](https://raw.githubusercontent.com/Ishikajj/advanced-econometrics-project/86684f56b4e2602f8d5bba21054d3c1397c61267/Haushofer_Shapiro_UCT_QJE_2016.pdf#page=8) · [调查顺序与附录](https://github.com/cooperrhindshaw28-prog/QSS-20-FinalP/blob/0544cae65cefe9c58c4ea7afc03a58a3226792d2/dataverse_files/Online%20Appendix.tar)

## 现实记录的复算

以下按家庭计数。前四格为 \((M,Y)=00,01,10,11\)。后三格分别为中介未知但输出 \(0\)、中介未知但输出 \(1\)、两项均未知。

| 分配组 | 全部家庭 | \(00,01,10,11\) | \(?,0\) | \(?,1\) | \(?,?\) |
| --- | ---: | --- | ---: | ---: | ---: |
| 小额一次发 | 193 | 5，1，100，72 | 5 | 1 | 9 |
| 小额分月发 | 173 | 0，0，110，41 | 7 | 1 | 14 |
| 大额加付 | 137 | 0，0，57，71 | 0 | 0 | 9 |

总计 503 户。按原始二值字段直接读取，32 个没有末次访谈日期的家庭也有结果零编码。作者程序把这 32 户标为失访。按访谈规则处理后，471 户有末次访谈，其中 451 户记录付款在访谈前，6 户在访谈后，14 户付款相对时点未知。复算脚本同时打印原字段表和访谈可用性表。

## 描述性联合表计算

合并发布样本的三个臂分布，计算共同响应函数最少例外率。只用完整案例归一化得到 \(5473/19328\)，约 28.32%。保留完整分配分母和已知的输出列，在所有可能补全中至少需要 \(3652/23701\)，约 15.41%。后一个值可由一对臂直接下界，\(110/173+71/137-1\)，对应分月臂的 \(10\) 与加付臂的 \(11\)。将仅知输出的记录置于相应的 \(M=0\) 格，把两项均未知的记录置于 \(00\)，全臂计算达到这个下界。该填法只是锐界见证。三臂在这组资料上没有比该臂对增加例外下界。

这些数字是发布样本联合格的描述性复验。付款先于访谈的二值量会把金额、累计到账和发放节奏均不同的记录放在同一格。金额与节奏可通过同层路径影响测量。项目没有对应的匹配假操作、独立到账核验或旁路上界，不能在此界上作 GCT 的物理模型判决。

## 重现

下面固定录入同一个数据文件。将 Python 块存为临时目录里的 `verify_kenya.py`，将锁定原文保存到同目录的 `mapping.md`。从仓库根目录执行命令。复算使用 pandas 2.2.3；数值界用本库的有理数计算器。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/cooperrhindshaw28-prog/QSS-20-FinalP/0544cae65cefe9c58c4ea7afc03a58a3226792d2/dataverse_files/UCT_FINAL_CLEAN.dta' -o /path/to/UCT_FINAL_CLEAN.dta
python3 -E /path/to/verify_kenya.py
~~~

~~~python
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys

import pandas as pd

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_mediator_exclusion import sharp_exception, sharp_exception_intervals

root = Path(__file__).parent
assert sha256((root / "mapping.md").read_bytes()).hexdigest() == "383c2e207ab0b1b3df2fce0ac825d7da064ddd596909ac3d9307c80aaf0a3467"
path = root / "UCT_FINAL_CLEAN.dta"
assert sha256(path.read_bytes()).hexdigest() == "a48302f11d3376e76486328db0cf4d6eda05923b132520978092fced411d47b4"

arms = ("treatXlumpXsmall", "treatXmonthlyXsmall", "treatXlarge")
date_names = ("firsttransferdate", "endlinedate")
roof = "asset_niceroof1"
base_schedule = ("treatXlump", "treatXmonthly")
data = pd.read_stata(path, columns=["surveyid", "treat", *arms, *base_schedule, *date_names, roof],
                     convert_dates=False, convert_categoricals=False)
assert data["surveyid"].notna().all()
for name in date_names:
    assert data[name].dropna().mod(1).eq(0).all()
    data[name] = pd.to_datetime(data[name], origin="1960-01-01", unit="D", errors="coerce")

groups = data[data.treat.eq(1)].groupby("surveyid")
assert groups.ngroups == 503
assert groups.nunique(dropna=True).le(1).all().all()
households = groups.first()
assert households[list(arms)].isin([0, 1]).all().all()
assert households[list(arms)].sum(axis=1).eq(1).all()
assert households[roof].dropna().isin([0, 1]).all()
assert households[list(base_schedule)].isin([0, 1]).all().all()
assert households[list(base_schedule)].sum(axis=1).eq(1).all()
joint_design = households.groupby(["treatXlarge", "treatXlump"]).size().to_dict()
assert joint_design == {(0, 0): 173, (0, 1): 193, (1, 0): 85, (1, 1): 52}
print("Counts by top-up and original lump-sum assignment:", joint_design)

raw = Counter()
interview = Counter()
for row in households.itertuples():
    arm = next(name for name in arms if getattr(row, name) == 1)
    payment, endline = (getattr(row, name) for name in date_names)
    valid_time = (pd.notna(payment) and pd.notna(endline)
                  and pd.Timestamp("2011-06-01") <= payment < pd.Timestamp("2013-02-01")
                  and pd.Timestamp("2012-08-01") <= endline < pd.Timestamp("2013-01-01")
                  and payment != endline)
    m = int(payment < endline) if valid_time else "?"
    value = getattr(row, roof)
    y = int(value) if pd.notna(value) else "?"
    raw[arm, m, y] += 1
    interview[arm, m, y if pd.notna(endline) else "?"] += 1

cells = [(m, y) for m in (0, 1, "?") for y in (0, 1, "?")]
print("Cells", cells)
for arm in arms:
    print(arm, sum(raw[arm, m, y] for m, y in cells))
    print("  Frozen raw field", [raw[arm, m, y] for m, y in cells])
    print("  With author endline availability", [interview[arm, m, y] for m, y in cells])


expected = [(193, [5, 1, 100, 72], [5, 1, 9]),
            (173, [0, 0, 110, 41], [7, 1, 14]),
            (137, [0, 0, 57, 71], [0, 0, 9])]
available, bounds, completed = [], [], []
for arm, (n, counts, unknown) in zip(arms, expected):
    assert sum(raw[arm, m, y] for m, y in cells) == n == sum(counts) + sum(unknown)
    assert [interview[arm, m, y] for m in (0, 1) for y in (0, 1)] == counts
    assert [interview[arm, "?", y] for y in (0, 1, "?")] == unknown
    assert sum(interview[arm, m, "?"] for m in (0, 1)) == 0
    available.append([F(k, sum(counts)) for k in counts])
    bounds.append(([F(k, n) for k in counts],
                   [F(k + unknown[i % 2] + unknown[2], n) for i, k in enumerate(counts)]))
    # Choose M=0 for records with known Y and cell 00 for records with neither measurement.
    added = [unknown[0] + unknown[2], unknown[1], 0, 0]
    completed.append([F(k + missing, n) for k, missing in zip(counts, added)])

reported = sharp_exception(available)[0]
best = sharp_exception_intervals(bounds)[0]
witness = sharp_exception(completed)[0]
paired = F(110, 173) + F(71, 137) - 1
assert reported == F(5473, 19328)
assert paired == best == witness == F(3652, 23701)
print("Available-case and all-assigned scores:", reported, best)
~~~

事前映射文本的 SHA-256 为 `383c2e207ab0b1b3df2fce0ac825d7da064ddd596909ac3d9307c80aaf0a3467`。

~~~text
# Kenya cash-transfer audit mapping before outcome values

Candidate: Haushofer and Shapiro, QJE 131(4), DOI 10.1093/qje/qjw025.
Author deposit DOI 10.7910/DVN/M2GAZN, original datafile 3346777.
Accessible immutable mirror commit 0544cae65cefe9c58c4ea7afc03a58a3226792d2.
UCT_FINAL_CLEAN.dta byte count 9768958 and SHA256 a48302f11d3376e76486328db0cf4d6eda05923b132520978092fced411d47b4.

Include every household flagged treat=1, regardless of payment or outcome. Deduplicate the repeated respondent rows by surveyid. For each selected variable, accept a single distinct nonmissing value across the household's respondent rows, retain missing if there is no such value, and report any discordance before calculating joint counts. Do not inspect other outcome fields or individual household output.

The three assigned categories are defined by the author's indicators treatXlumpXsmall, treatXmonthlyXsmall, and treatXlarge, each required to be one-hot on assigned households. The large category is a later randomized top-up of the base transfer. Untreated households are outside these three assigned categories and no missing dates are imputed as zero. Separately record expected and available assignment coverage.

M=1 if a valid recorded first program payment date (firsttransferdate) precedes the household's recorded first endline interview date (endlinedate). M=0 if both dates are valid and the payment date is later. Use unknown if either date is missing, noncredible under the paper's calendar windows, or at the same date resolution. For valid date windows use June 2011 through January 2013 for transfers and August through December 2012 for interviews, the source's stated periods. The measure is recorded first payment, not amount, spend or all installments.

Y is the single prespecified binary endline report asset_niceroof1 (has non-thatched roof). Retain all missing Y separately. Report all joint cells (0,0), (0,1), (1,0), (1,1), and the cells that have unknown M or missing Y, with full arm denominators. This is a descriptive ordinary same-layer calibration. No GCT mediation, exclusion, or cross-layer claim follows from this archive. No outcome significance testing or restriction to observed-compliance rows.
~~~

## 研究续接

这份样本的付款时点只识别了低分辨率中介。接下来核对中介粗分何时会误报违反排除条件，以及细分实际输入能恢复多少可识别性。跨层经验线仍优先寻找能独立记录细分实际状态和旁路的装置。
