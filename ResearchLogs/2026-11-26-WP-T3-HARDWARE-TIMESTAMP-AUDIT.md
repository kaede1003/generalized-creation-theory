# 目标 3 · 两类公开硬件的时钟与记录准入

从 `09199a9` 接续。联合历史判据要求请求、实际状态历史和后续读出能在同一试次核对。新检查两种普通硬件归档，先锁定数据字段、时钟与文件覆盖，再读取记录时钟。没有比较压力、位移、车速、载荷、燃料或功率的结果数值。[联合历史判据](2026-11-26-WP-T3-JOINT-HISTORY-READOUT.md)

## 动力计档案

固定研究镜像提交 `f7aa9e61ab2b05264597b78b71dca6d39e9e1cd1` 中的 Toyota Mirai 单次运行 `61712010`。发布镜像来自车辆建模研究，引用 Argonne APRF；本环境未能访问 Argonne 的原入口。CSV 有 138 列，34,041 行数值时钟且无缺行宽。时钟 `Time__s_RawFacilities` 从 −30 秒到 3373.997 秒。34,040 个相邻时间增量中有 34,037 个为 0.1 秒，3 个为 0.099 秒，严格递增。还核对命令车速、动力计实测车速、独立测力、计量氢气流量、分别测得的电池与燃料电池功率字段。共同数据行未验证不同通道的独立延时。燃料电池与电池电功率同次观测也没有给出两条独立的随机写入路线和相同实际历史。此源可复验记录时钟，仍缺路线分配和通道对时标定。[固定数据](https://github.com/mohammadfbk/Integration-of-Component-sizing-and-DRL-based-energy-management-strategy-for-FCEVs/blob/f7aa9e61ab2b05264597b78b71dca6d39e9e1cd1/01_FCHEV%20model%20validation/61712010.csv)

## 气动肌肉装置

固定 Bazina 仓库提交 `2885707dda9f68dc5915aa58ea622a39f4bca284`。LQI 和 PID 两验证文件各 90,002 行，均有参考位置、实际位移、实际压力、命令电压以及列名为 `t[ms] ` 的时间相关数据。两文件的时间相关值都恒为 10.000。核对作者分析程序第 107–125 行后确认，它将该列解析为循环周期 `loop_dt_ms`，绝对的观测位置通过行号和预定参考序列整理。以 10 毫秒周期可构造名义时间轴。公开表缺少独立逐样本采集戳和通道间延时校准，无法据这列定量验证时间抖动、漏采或压力传感先于位移读出。说明还记载不同通道做了不同倍数的过采样和三点中值滤波。两控制算法驱动同一物理气动组件，公开表无独立物理路线及同历史分配，无法验收同值或同历史因果对照。[作者协议](https://github.com/tbazina/pam_lqi_pid/blob/2885707dda9f68dc5915aa58ea622a39f4bca284/README.md#L3-L34) · [时间字段解释](https://github.com/tbazina/pam_lqi_pid/blob/2885707dda9f68dc5915aa58ea622a39f4bca284/scripts/analyze_final_controller_validation.R#L107-L125) · [固定记录目录](https://github.com/tbazina/pam_lqi_pid/tree/2885707dda9f68dc5915aa58ea622a39f4bca284/experiment)

两档案各自核验了可用时间字段和独立读出通道。实验重启还需已校准的实际采集对时、全量路线分配、共同目标历史、校准后的采集中介及晚到独立输出。下一项将时钟相对误差和测量误差纳入历史距离，单列哪些未校准误差会使判据失效。

## 复算

将下段保存为 `verify_clock_archives.py`。它只读取完整性、行列、字段名称和时钟取值，使用十进制定点差。两个气动文件内的字段据原版保留了末尾空格。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/mohammadfbk/Integration-of-Component-sizing-and-DRL-based-energy-management-strategy-for-FCEVs/f7aa9e61ab2b05264597b78b71dca6d39e9e1cd1/01_FCHEV%20model%20validation/61712010.csv?format=original' -o 61712010.csv
base='https://raw.githubusercontent.com/tbazina/pam_lqi_pid/2885707dda9f68dc5915aa58ea622a39f4bca284/experiment'
curl -fLsS "$base/LQI_vel_validation_experiment.csv" -o pam-lqi.csv
curl -fLsS "$base/PID_validation_experiment.csv" -o pam-pid.csv
python3 -E verify_clock_archives.py .
~~~

~~~python
import csv
from collections import Counter
from decimal import Decimal, InvalidOperation
from hashlib import sha256
from pathlib import Path
import sys


def clock_file(path, digest, time_key, columns):
    assert sha256(path.read_bytes()).hexdigest() == digest
    increments = Counter()
    width_counts = Counter()
    time_states = Counter()
    previous = None
    first = None
    with path.open(newline="") as stream:
        reader = csv.reader(stream)
        header = next(reader)
        assert all(key in header for key in columns)
        time_column = header.index(time_key)
        for row in reader:
            width_counts[len(row)] += 1
            if len(row) != len(header):
                previous = None
                continue
            try:
                time = Decimal(row[time_column])
            except InvalidOperation:
                time_states["unparseable"] += 1
                previous = None
                continue
            if not time.is_finite():
                time_states["nonfinite"] += 1
                previous = None
                continue
            if first is None:
                first = time
            if previous is not None:
                increments[time - previous] += 1
            time_states["finite"] += 1
            previous = time
    print(path.name, len(header), dict(width_counts), dict(time_states))
    print("First and last:", first, previous)
    print("Increments:", increments.most_common(8))
    print("Distinct, repeat, backwards:",
          len(increments), increments[Decimal(0)],
          sum(count for delta, count in increments.items() if delta < 0))
    return width_counts, time_states, increments, first, previous


root = Path(sys.argv[1])
dyno = ("Drive_Trace_Schedule__mph", "Dyno_Spd__mph", "Dyno_LoadCell__N",
        "GaseousFuel_Low_Flow__gps", "GaseousFuel_High_Flow__gps",
        "HVBatt_Power_Hioki_analog10hz__P1__kW", "FC_Out_Power_Hioki_analog10hz__P2__kW")
table = clock_file(root / "61712010.csv",
           "6e7ba6cfc954ae242be60542724d5d802eb3db665769eeed77aaaa16a01828ef",
           "Time__s_RawFacilities", dyno)
assert table[:3] == ({138: 34041}, {"finite": 34041},
                     {Decimal("0.1"): 34037, Decimal("0.099"): 3})
pam = ("xref[mm]", "s[mm]", "p[bar]", "u[V]")
lqi = clock_file(root / "pam-lqi.csv",
           "6685928b0cdbba2130a700a911d81aa1173fa563bbc799aecec597ae31242ff0",
           "t[ms] ", pam)
pid = clock_file(root / "pam-pid.csv",
           "f6d629f86559be14e0da6a6caa13cd01628f4c2a18dac71886718649f41cab0c",
           "t[ms] ", pam)
assert lqi == pid == ({5: 90002}, {"finite": 90002},
                      {Decimal(0): 90001}, Decimal(10), Decimal(10))
~~~

动力计与气动两项事前锁定文本的 SHA-256 分别为 `6bb927b456b0fd25128e0942d5eb0f5ee905dfe6531f9e0c4cf21554169fcc01` 和 `75dd184290f54adf96defe5ae803bc0241f2bb9ea726c1d54343fc6e25da15f4`。

~~~text
Clock and schema check only for pinned Argonne mirror run 61712010. Before opening records beyond header, fix this scope: verify file bytes/hash, complete CSV row and column counts, the time field Time__s_RawFacilities as finite seconds, its consecutive increments including repeats or backwards jumps, and presence of commanded trace, actual dyno speed, load-cell force, metered fuel and independent power channels. Do not score actual speed, load, fuel or power outcomes, infer per-channel relative timing from common rows, or infer two actuator assignments from multiple sensor channels. Only a paired independently verified route comparison could qualify for the GCT joint-history test.
~~~

~~~text
Clock and schema check only for pinned pneumatic muscle LQI and PID validation archives. Verify files, row and column count, presence of displacement, pressure, command and logged t[ms], and finite consecutive time increments, including repeats, backwards jumps and a count of recorded intervals equal to 10ms. No pressure/displacement/outcome comparisons before validation of the trial route assignment, independent attained trajectory reference and baseline reset. Treat the controllers as two software policies for the same physical actuator. Common time columns are not per-channel alignment measurements.
~~~
