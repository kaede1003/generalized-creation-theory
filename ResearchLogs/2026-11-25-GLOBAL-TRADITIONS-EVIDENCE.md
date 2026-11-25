# 全球传统知识与经验对照首批记录

工作包 WP-E1，基准 `7e2165e`。专责资料子代理 `global_evidence` 使用 `gpt-6.2-sol / medium`，核对新增的南亚、西非和中美洲材料。先前调查已登记中国六爻、奇门、梅花易数和西方本命占星。每项记录保留出处、可观察规则、竞争解释和证据范围。[研究设计](../docs/superpowers/specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-e1-全球传统知识与证据索引) · [前轮调查](2026-11-25-DIVINATION-OBSERVATION-INQUIRY.md)

## 已查原文、馆藏与复算

| 地区和传统 | 核对过的材料和方法 | GCT 可检验问题与边界 |
| --- | --- | --- |
| 中国六爻、奇门、梅花易数 | 既有调查读过特定传本和四库本，核对六爻投掷、奇门历法排盘和梅花时间编码。在所用年月日起卦版本中，固定年、月、时支后，初二和廿六可给出相同上下卦和动爻。 | 符号编码压缩时间信息。若将现场观察一并纳入，先规定背景可用范围和可测的目标，再比较新增读出有无预测增益。[原典定位与复算](2026-11-25-DIVINATION-OBSERVATION-INQUIRY.md#一个可复算的时间读出反例) |
| 西方本命占星 | 既有调查读过托勒密《四书》和 Carlson 作者预印本。后三选一人格匹配试验首选命中 `40/116`，接近 `1/3` 机会基线，低于该方案的事前预期。 | 可比对象是该具体人格匹配协议。若使用本命图作为已知时间、地点和固定星历的派生读出，比较基线应保留同样的资料与历法信息。[已查预印本与历史版本](2026-11-25-DIVINATION-OBSERVATION-INQUIRY.md#四种方法可提取的结构) |
| 南亚 Jyotiṣa | GRETIL 收录的瓦拉哈米希拉《Bṛhajjātaka》1.4–1.9 记录黄道及九分区等分法。转录注明 Oriental Books Reprint Corporation 的 1979 年第二版和转录者。 | 固定规则下，完整星位可映射到较粗的黄道分区和较细的九分区读数。可以检查相邻读出如何对应，及分界误差对解释的影响。占星术的实测预测另需样本和对照。[版本说明](https://github.com/INDOLOGY/GRETIL-mirror/blob/0baf718d8e450821eb0403c03aacc9a4a82316d7/gretil.sub.uni-goettingen.de/gretil/corpustei/sa_varAhamihira-bRhajjAtaka.xml#L40-L55) · [星位和分区规则](https://github.com/INDOLOGY/GRETIL-mirror/blob/0baf718d8e450821eb0403c03aacc9a4a82316d7/gretil.sub.uni-goettingen.de/gretil/corpustei/sa_varAhamihira-bRhajjAtaka.xml#L367-L400) |
| 西非约鲁巴 Ifá | 芝加哥艺术博物馆公开目录列出占卜盘 Opon Ifa，入藏号 `1999.289`，及敲器 Iroke Ifa `2000.316–317`。已读的一份二手规则实现记录八次有效取样，依次写成两列各四项的二元划记。 | 馆藏支持器物记载。该实现的标记空间组合数是 `2^8=256`，取样分布还需实际记录。比较符号预测时，可留存原始取样和无效尝试，核对问事背景以及按实际符号频率产生的独立对照。[馆藏 JSONL，第 93373 与 95871–95872 行](https://raw.githubusercontent.com/art-institute-of-chicago/api-data/8c7e65089ac8145a241f237e065c81861a35f359/getting-started/allArtworks.jsonl) · [二手实现的取样规则](https://github.com/catidegla/fadu/blob/7ce4a053e5c057d7b4653de660f33504c2e14a86/README.md#L165-L185) |
| 中美洲玛雅历算 | Guthe 1921 年的 Peabody Museum 研究附有《德累斯顿手抄本》第 51–58 页影印。第 54b 页第 2–4 列的计数是 `8149 → 8326 → 8474`，差值为 `177、148`，对应日标 `10 Caban → 5 Ix → 10 Ik`。编号和日名周期分别为 `13`、`20`。 | 两项周期读出必在 `260` 日后重合，累积日数可保留差异。这是可计算的时间读出案例。日食关联还需事先固定历法对齐和可见性规则。Guthe 同时讨论偶合、预先计算和回顾记录，也转述一项在所选时期内未能匹配尤卡坦可见日食序列的比较。[原页影印](https://github.com/GITenberg/A-Possible-Solution-of-the-Number-Series-on-Pages-51-to-58-of-the-Dresden-Codex_42346/blob/a290083be1d8adacfe790d634d7cc9c2aec7d683/42346-h/images/dresden.jpg) · [转录与计数规则](https://github.com/GITenberg/A-Possible-Solution-of-the-Number-Series-on-Pages-51-to-58-of-the-Dresden-Codex_42346/blob/a290083be1d8adacfe790d634d7cc9c2aec7d683/42346.txt#L126-L172) · [竞争解释与失败记录](https://github.com/GITenberg/A-Possible-Solution-of-the-Number-Series-on-Pages-51-to-58-of-the-Dresden-Codex_42346/blob/a290083be1d8adacfe790d634d7cc9c2aec7d683/42346.txt#L735-L837) |

西非 UNESCO 条目、若干原始从业者著作、博物馆对象全页及南亚 Narlikar 等人的统计试验出版方全文在当前环境返回 `403`。馆藏与可读编码实现分开登记。南亚实测研究保留为书目线索。这一批新增结果的支持范围是历史规则和可复算的数学结构。[南亚实测研究线索](https://www.currentscience.ac.in/Volumes/96/05/0641.pdf)

## 埃及墨镜占验的判分约定案例

Edward William Lane 在《现代埃及人的风俗习惯》第十二章第 252 页记录一次墨镜占验。Lane 点名纳尔逊后，读者先说来人失去左臂，随即改称左臂贴在胸前。Lane 在听到答复后才问所见是否如镜中倒影，并在术者确认后将描述判为无误。Southey 转述的纳尔逊呈文也记载他失去的是右臂。Lane 另记首次三名读者中一名部分成功、两名完全失败，并称术者通常会让初答有误的读者退出。这些记载可用于核对判分约定和停试规则，无法据此估计命中率或判定因果效应。[Lane 第 252 页](https://github.com/GITenberg/An-account-of-the-manners-and-customs-of-the-modern-Egyptians_70796/blob/6604d2235fae4d35af9e9a400ac8b0f0b7d097ee/70796-0.txt#L11807-L11825) · [首次三名读者](https://github.com/GITenberg/An-account-of-the-manners-and-customs-of-the-modern-Egyptians_70796/blob/6604d2235fae4d35af9e9a400ac8b0f0b7d097ee/70796-0.txt#L11663-L11682) · [停试记载](https://github.com/GITenberg/An-account-of-the-manners-and-customs-of-the-modern-Egyptians_70796/blob/6604d2235fae4d35af9e9a400ac8b0f0b7d097ee/70796-0.txt#L11876-L11892) · [Southey 第四章](https://github.com/GITenberg/The-Life-of-Horatio-Lord-Nelson_947/blob/a41940edd8a2487e2b6bb6f7f004d66f937fec8d/947.txt#L3077-L3094)

取两次独立试验，每次目标和作答都是相互独立的公平二元位。若看到答案后才在「照录」和「左右互换」中选一条规则统一判分，两次原始作答全对或全错各有 `1/4` 的概率，选后得分均为 `1`。一对一错有 `1/2` 的概率，选后得分为 `1/2`。因此这两次试验的期望得分为 `1/4 + 1/4 + (1/2)(1/2) = 3/4`。将选出的规则用于独立留出试验，期望得分仍为 `1/2`。

若做前瞻比较，先固定方向约定和评分规则，并向读者及现场主持者隐去目标答案。对每次尝试记录首答、改答及无读出，按预定规则将无读出计为未命中。以全部尝试为分母，与按同一规则判分的随机对照比较，并单列有读出的比例。这样可以检验表面命中是否来自判分选择、停试或普通线索。

## 与数学工作包的交接

- WP-C1 可将上述材料写成测量记录或读出通道。以现场符号和固定历法图式为对照，比较良好记录的背景下还能获得多少预测增益。若观察到增益，进一步检验是背景遗漏、普通天文周期、判读者访问额外线索，还是候选的新信息通道。[首包精确对照](2026-11-25-DIVINATION-OBSERVATION-INQUIRY.md#从符号准确率转向背景之外的预测信息)
- WP-C2 可借用精细累积数和粗周期标签的模型。确切的版本规则足以说明同日标纤维可包含不同日期，也能为跨分辨率的一致性构造观测见证。对不同传统独立定义的符号，须先找到同一个可度量的共同读出，才能用跨层相容准则。[观察细化接口](../GCT/Hierarchy/ObservationOrder.lean)

经验阶段的候选结果须在相同背景和同一目标上定义。用已知机制或随机对照先给出基线，再报告支持、失败或无区分力的结果。如果资料缺少可复核样本或竞争解释产生相同预测，记录边界并结束该项经验归因。[经验边界](../docs/APPLICATION_CATALOG.md)

后续核对补入法国运动员占星研究档案。固定版本前 `1066` 条对应研究名录，区段 `1` 或 `4` 有 `201` 条。档案只含入选冠军，适用于原始区段计数和抽样边界核对。独立验证的条件预测仍需与背景相配的比较记录。补记同时比较了 Carlson 的汇总资料和 Transparent Psi 的逐试次字段，并复算同一批数据拟合和评分产生的增益。[实测资料复算及适用范围](2026-11-25-WP-E1-EMPIRICAL-SCORING-READINESS.md)
