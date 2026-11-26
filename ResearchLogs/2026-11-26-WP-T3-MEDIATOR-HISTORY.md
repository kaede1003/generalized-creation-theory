# 目标 3 · 写入路线、实际状态历史与四水箱筛查

从 `beec81a` 接续。上包的同值路线比较要求记录可验证的实际中介值。若中介有记忆，终点同值仍可能留下传播差异。本包筛查真实四水箱平台的路线和读出，再给出时序不足时的反例与稳健界。[实际钳位的精确界](2026-11-26-WP-T3-MATCHED-CLAMP-ROUTES.md)

## 公开资料的准入检查

Putri 等的 InTaSet 来自实际互联水箱，含开环、闭环和传感器故障资料。固定 Git 提交 `2acbd9f07566be2932ef8615a5e39fd18d87b36b`。ZIP 有 6,107,043 字节、12 个 Excel 工作簿。归档通过完整性检查。事前只核对文件、表头、维度、处理定义与独立测量可用性，工作表数值行未用于结果分析。[作者说明](https://github.com/Moazeni-s-Concise-Lab/InTaSet/blob/2acbd9f07566be2932ef8615a5e39fd18d87b36b/README.md) · [研究归档](https://doi.org/10.5281/zenodo.17652851) · [固定 ZIP](https://github.com/Moazeni-s-Concise-Lab/InTaSet/blob/2acbd9f07566be2932ef8615a5e39fd18d87b36b/InTaSet.zip)

| 四水箱资料 | 工作表维度所报行数（含表头） | 可见字段 |
| --- | ---: | --- |
| M1，训练／验证 | 20,773／3,114 | 各四水箱和两泵通道。训练表首列表头为空，验证表标为 Time |
| M2，训练／测试 | 21,001／3,001 | Time、四水箱、两泵 |
| 故障线干净训练 | 11,972 | Time、四水箱、两泵 |
| 故障线三场景 | 各 3,001 | Time、四水箱、两泵、Label |

两个泵和不同水箱为独立操作与后续读出的候选。公开说明和表头尚无法核验各运行的随机路线、相同实际设值、泵命令与实际流量的区分，或水位是否有独立校准参照。故障标签对应不同传感器场景，也未指定同一背景下的独立写入路线。到达两个控制模式的同一数值不能直接当作同一中介处理。该份档案止于准入检查。重启需要明确泵流量真值、路线分配和旁路、背景复位、统一时钟上的完整实际中介轨迹与随后输出。

## 终点相同的历史反例

令两条路线的中介两时点历史分别为 \((0,0)\) 与 \((1,0)\)，低层随后读出取第一个时点的中介。两路终点都为零，输出却相反。完整历史的纯中介函数 \(f(h)=h_1\) 精确实现全部记录，终点纯中介则需要 100% 例外。随机路线分配和完美终点测量均与这个例子一致。若研究允许记忆，须把影响窗口内的实际轨迹设为中介；若要只用终点，须另行检验足以排除历史影响的规定。

## 可校准的时序容差

固定轨迹距离 \(d\)、共同目标历史 \(h_*\) 和两路线的实际偏差上界 \(\delta_0,\delta_1\)。固定同一潜在类型 \(t\) 下的纯中介概率函数 \(q_t(h)\in[0,1]\)。独立标定给出对所有干净类型共同有效的 Lipschitz 常数 \(L\)。潜在类型共用总体，并有一个独立例外比例上界 \(e\) 涵盖两路中任一路越界、旁路和读出失败。对干净类型有

\[
|q_t(h_1)-q_t(h_0)|\le\rho=\min\{1,L(\delta_0+\delta_1)\}.
\]

二路总体事件率的绝对差至多为 \(\rho+(1-\rho)e\)。三角不等式先界定历史差，取期望时用干净类型的 \(\rho\) 和其余类型的 1 给出上界。以两类质量 \(1-e,e\) 分别具有同方向差值 \(\rho,1\) 即可达到常数级上界。比如在实线轨迹参数中，干净类型用截到 \([0,1]\) 的线性响应并令两条路径的偏差分居目标两侧，随后任意设置例外类型。比较时使用同时覆盖的事件率及校准界。真实路径若有未观测部分，现有记录通常无法给出适用的 \(d\) 或 \(L\)。

现实线的最低新增字段是各条路线的全分配清单、实际操纵与独立参照、固定测量窗口、实际历史偏差及记录缺口、物理旁路监测、下游读出。若数据无法支持历史匹配，优先研究可独立控制历史和终点的普通硬件对照。

## 复算

把下面代码保存为 `verify_intaset.py`。使用 Python 3 与 openpyxl 3.1.5，只读取工作簿元数据及第一行。另有小型有理数核对，检验终点反例与混合界的等号。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/Moazeni-s-Concise-Lab/InTaSet/2acbd9f07566be2932ef8615a5e39fd18d87b36b/InTaSet.zip' -o InTaSet.zip
python3 -E verify_intaset.py InTaSet.zip
~~~

~~~python
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import sys
from zipfile import ZipFile

import openpyxl

path = Path(sys.argv[1])
assert path.stat().st_size == 6107043
assert sha256(path.read_bytes()).hexdigest() == "a0aac3b0985bec232afa8f9e95cd87612515904f5e574bc483777e4d532e8c85"
with ZipFile(path) as archive:
    files = sorted(name for name in archive.namelist() if name.lower().endswith(".xlsx"))
    assert len(files) == 12
    seen = {}
    for name in files:
        workbook = openpyxl.load_workbook(BytesIO(archive.read(name)), read_only=True, data_only=True)
        sheet, = workbook.worksheets
        header = next(sheet.iter_rows(min_row=1, max_row=1, values_only=True))
        seen[Path(name).stem] = sheet.max_row
        print(name, sheet.title, sheet.max_row, header)
        workbook.close()
assert seen["InTaSet-ID-4T-M1_Training"] == 20773
assert seen["InTaSet-ID-4T-M1_Testing"] == 3114
assert seen["InTaSet-ID-4T-M2_Training"] == 21001
assert seen["InTaSet-ID-4T-M2_Testing"] == 3001
~~~

~~~python
from fractions import Fraction as F

history = [(0, 0), (1, 0)]
outputs = [h[0] for h in history]
assert len({h[-1] for h in history}) == 1 and len(set(outputs)) == 2
for denominator in range(1, 13):
    for clean_gap in range(denominator + 1):
        for exceptional in range(denominator + 1):
            rho, e = F(clean_gap, denominator), F(exceptional, denominator)
            assert (1 - e) * rho + e == rho + (1 - rho) * e
~~~

准入口径预先锁定，文本 SHA-256 为 `fa8cdc6ebe995b3383fddd0846acb0d354117414e79d836beb3f3dfddff34416`。

~~~text
Screen pinned InTaSet four-tank laboratory release for independent actuation routes. Before comparing level values, use the publisher's channel map/configuration to designate command routes, repeated reset/background, a physically measured candidate mediator downstream of the requests, and a distinct later output. Verify recorded actual mediator trajectory/target under each route, common target support, a joint clock, direct-path monitors and complete issued runs. File counts, column schema and clock/metadata checks are allowed; keep levels and outcome scores unopened until a qualifying comparison is defined. Ordinary hardware calibration only. A shared numerical target or closed-loop control under another sensor condition does not establish independent routes.
~~~
