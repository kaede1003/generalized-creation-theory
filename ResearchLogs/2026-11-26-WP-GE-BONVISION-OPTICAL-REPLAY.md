# WP-GE BonVision 光电记录的独立复算

Lopes 等的 *Creating and controlling visual environments using BonVision*（2021）用显示屏光电读数区分发出命令和刺激实际送达。发布正文给出作者归档的基准版本 `7205c04aa8fcba1075e9c9991ac117bd25e92639`。定位到 16 个光电 CSV，来自不重叠纹理的两组刷新设置。图 4A 的命令到显示延时和图 4D 的影片回放所需文件，在这个归档提交中缺失。[论文出版方 XML](https://github.com/elifesciences/elife-article-xml/blob/fd1dc838111d3af28d71e6f13c0caffc8af6e366/articles/elife-65541-v3.xml) · [固定作者数据](https://github.com/bonvision/benchmarks/tree/7205c04aa8fcba1075e9c9991ac117bd25e92639) · [各图的输入路径](https://github.com/bonvision/benchmarks/blob/7205c04aa8fcba1075e9c9991ac117bd25e92639/analysis/figures.py#L87-L163)

在读取数值前，以发布脚本的检测设置固定复算。先对光电样本做差分，保留严格超过阈值的片段起点，再以超过 1.5 秒的相邻起点间隔切分区块。对每个区块的起点间隔除以二并换算毫秒，汇总分母与合并中位数。除以二与原脚本每完整光电周期对应两帧的约定相同。合并中位数是本次复算口径。每行是采样记录，间隔也含同一文件内的重复，以下为描述统计。[两组设置](https://github.com/bonvision/benchmarks/blob/7205c04aa8fcba1075e9c9991ac117bd25e92639/analysis/figures.py#L40-L53) · [发布检测代码](https://github.com/bonvision/benchmarks/blob/7205c04aa8fcba1075e9c9991ac117bd25e92639/analysis/fps.py#L16-L25)

| 归档设置 | 文件与样本行 | 严格阈值与最大正差分 | 起点、区块、有效间隔 | 半个起点间隔的中位数 |
| --- | --- | --- | --- | --- |
| BonVision，60 Hz | 8 个文件，689,298 行 | 50，最大 41 | 0、0、0 | 无定义 |
| BonVision144Hz，144 Hz | 8 个文件，741,598 行 | 20，最大 44 | 16,455、96、16,359 | 7.008 毫秒 |

两套独立解析及发布的 `fps.load` 给出一致的起点与间隔数。60 Hz 组的阈值超出全部观测跳变，因此按发布设置无法恢复中位数。程序保留发布阈值以复验这一差异。144 Hz 的半间隔是读出时序的代理量。实际漏帧和命令至触发的延时还需相应的逐帧信号或配对时间戳。

对匹配反馈，重启条件是同时得到每次命令、实际输出时刻、回放来源、分组及下一轮结果。两臂各自以带独立真值的读出校准。缺乏这种连接记录时，现有数据能约束显示时序，跨层影响的经验归因仍待验证。[可执行反馈协议](../docs/FEEDBACK_VALIDATION_PROTOCOL.md)

~~~bash
git clone https://github.com/bonvision/benchmarks.git
git -C benchmarks checkout --detach 7205c04aa8fcba1075e9c9991ac117bd25e92639
python3 -E scripts/replay_bonvision_optical.py benchmarks
~~~

复算核对文件清单摘要 `28092c73309e00981bdedce3c1abe463d8feb24e30803c7bccd8d47e5c25fd17`。每个光电文件以字节摘要、两个空格和相对路径组成清单的排序行。原作者读取前四列，复算保留此约定，实测行有附加列。[复算源码](../scripts/replay_bonvision_optical.py)
