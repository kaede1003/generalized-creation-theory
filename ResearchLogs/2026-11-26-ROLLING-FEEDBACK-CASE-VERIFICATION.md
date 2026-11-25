# 首周期材料核查与可复算对照

本次优先核对来源与程序时序，再衡量证据能约束哪条模型假设。可用少量资料定位错误、核查记录完整性和触发反例。底层数学以明确输入和独立证明推进，经验结论随所用观测范围而定。[循环验证设计](../docs/superpowers/specs/2026-11-26-rolling-verification-design.md)

## 单组词语回忆实验

Cándido Otero、Alissa Hoevenaars 的课程复现报告 `Foreseeing the future in a recall task: a replication study`（2021）附有可下载的 11 页报告、开源实现和事件数据。报告 PDF 第 3 页描述 48 词呈现、意外回忆、随机选择 24 词及后续练习。对照实现发现，JavaScript 初始化时已从四类词各选 6 个，并在开场试次记录整组 `targetWords`。固定提交的事件数据能复核既定的顺序，开场目标先落日志，回忆居中，实际练习在后。报告所说在回忆后随机选词，与这一实现及日志不一致。[PDF 第 3 页](https://github.com/omcandido/test_bem/blob/af17022682da2fd2c851cfd5083157558431fdb3/Report.pdf) · [初始化选词](https://github.com/omcandido/test_bem/blob/af17022682da2fd2c851cfd5083157558431fdb3/data_includes/main.js#L1-L16) · [开场记录](https://github.com/omcandido/test_bem/blob/af17022682da2fd2c851cfd5083157558431fdb3/data_includes/main.js#L43-L49) · [回忆顺序](https://github.com/omcandido/test_bem/blob/af17022682da2fd2c851cfd5083157558431fdb3/data_includes/main.js#L211-L268)

实际可检验的是回忆与**事先生成、当时未向参与者公布、稍后才练习的词组**是否有关联。把目标是否在回忆后才产生作为竞争前提，需要另外安排目标生成及盲封。本批只有一套在线实现。使用参与者为配对单位，对重复词和不明确的拼写校正按报告方法处理，随后同时保留报告筛选和全样本敏感性分析。每人的加权分数为 `100(P−C)(P+C)/576`，`P,C` 分别为练习组和未练习组中回忆正确的词数。[原预处理](https://github.com/omcandido/test_bem/blob/af17022682da2fd2c851cfd5083157558431fdb3/analysis/preprocess.R#L274-L350)

| 范围 | 参与者 | 每组词机会 | 练习词和对照词命中 | 加权分数平均值 | 双侧配对单位比较 |
| --- | ---: | ---: | --- | ---: | --- |
| 按报告筛选 | 40 | 960 | 345、336 | `0.047743` 个百分点 | `t(39)=0.032051`，`p≈0.97460` |
| 全部样本 | 43 | 1,032 | 385、378 | `−0.165536` 个百分点 | `p≈0.90995` |

按报告的均值及四分位距筛选，三个排除对象的总正确词数为 2、33、47。两种处理所得均值接近零。样本规模、单次在线实现及目标生成时序限制了可归因问题。原报告的零差比较可在参与者单位上复算。这份数据可用于练习结果计分和核查实验时序，未来生成目标的推断仍缺对应的数据。[报告结果表](https://github.com/omcandido/test_bem/blob/af17022682da2fd2c851cfd5083157558431fdb3/Report.pdf)

固定提交为 `af17022682da2fd2c851cfd5083157558431fdb3`。事件表 SHA-256 为 `3e0d50f679874a3164dbc55320e180830a8af7c55498a0cf036fceae0ec0385b`，词表为 `aed042d63cdfc30afe5776cd0774ba7267478314aace81e2fd33b21a3f19a315`。脚本核对输入、重复、日志顺序和配对计分，仅输出汇总。[事件表](https://raw.githubusercontent.com/omcandido/test_bem/af17022682da2fd2c851cfd5083157558431fdb3/analysis/results.csv) · [词表](https://raw.githubusercontent.com/omcandido/test_bem/af17022682da2fd2c851cfd5083157558431fdb3/analysis/words.csv) · [复算脚本](../scripts/replay_retroactive_recall.py)

```bash
python3 scripts/replay_retroactive_recall.py results.csv words.csv
```

## Leonora Piper 通灵会谈的来源与对照

固定转录 `Mrs. Piper & the Society for Psychical Research` 是 Michael Sage 一书的 1904 年英文节译。该书转载 Lodge 第 47 次会谈记录，标出 Alfred 的当场笔记和 Oliver 的会后评注。被引的原始学会会刊原件本轮未能直接获取。镜像正文可核内容包括在会谈时接触戒指后被认为吻合的一项往事、与描述不符的手杖，以及现场报告者说明在此之前她已获知的一项行程。[版本说明](https://github.com/GITenberg/Mrs.-Piper--amp--the-Society-for-Psychical-Research_19376/blob/70e6c43b3efa04fbb50518c58ae9fcb4b3ff6676/19376.txt#L37-L75) · [会谈记录](https://github.com/GITenberg/Mrs.-Piper--amp--the-Society-for-Psychical-Research_19376/blob/70e6c43b3efa04fbb50518c58ae9fcb4b3ff6676/19376.txt#L1346-L1366) · [吻合、错误与已知线索](https://github.com/GITenberg/Mrs.-Piper--amp--the-Society-for-Psychical-Research_19376/blob/70e6c43b3efa04fbb50518c58ae9fcb4b3ff6676/19376.txt#L1433-L1470)

引文描述多数来访者使用假名，并限用人物资料。同书还有独立目标活动的尝试，报告中有吻合项与房间描述错误。现存节录可用来查假名、物件接触、事后判断和已知线索的具体问题。没有完整试次分母、锁定的诱饵和盲评分时，无法复算整组命中率。后续若有完整材料，先检验真实目标能否在同规则下与配对诱饵区分，再研究普通交流、既有知识和选择性记录所能解释的结果。[制约与假名](https://github.com/GITenberg/Mrs.-Piper--amp--the-Society-for-Psychical-Research_19376/blob/70e6c43b3efa04fbb50518c58ae9fcb4b3ff6676/19376.txt#L1205-L1242) · [另一次远处目标报告](https://github.com/GITenberg/Mrs.-Piper--amp--the-Society-for-Psychical-Research_19376/blob/70e6c43b3efa04fbb50518c58ae9fcb4b3ff6676/19376.txt#L1611-L1620)
