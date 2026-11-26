# 目标 3 · 实测冲击力与配对加速度的复算

从 `967da03` 接续。上一轮转镜只有记录波形，无法核验它是否由放大器后独立测得。本包检查新的普通台架资料能否在一个粗类别内，用物理输入传感器和独立输出传感器给可复算的同试次配对。[转镜留出复算](2026-11-26-WP-T3-STEERING-MIRROR-REPLAY.md) · [共同回放判据](2026-11-26-WP-T3-SHARED-REPLAY-CALIBRATION.md)

## 来源与预定口径

University of Ljubljana LADISK 的 `pyFRF` 示例 `impact2_response0.lvm` 在同一个指定激励位置和响应位置手工重复五次。两通道记录触发力（N）及触发加速度（m/s²）。五段各有 51,200 个成对样本，两个通道的头部日期、起始时间、共享 `X0` 及采样间隔一致。独立传感量的成对记录可用，传感器彼此的采集延迟没有更细的校准。段间记录时标差约 2.26–3.07 秒，长于一秒记录窗。中间的机械状态进程未观测，因此该时间间隔只确认记录分开。[作者示例](https://github.com/ladisk/pyFRF/blob/12de2021932ccbb316a84b61decc29835223662b/Showcase.ipynb) · [固定原件](https://raw.githubusercontent.com/ladisk/pyFRF/12de2021932ccbb316a84b61decc29835223662b/data/impact2_response0.lvm)

原件 5,156,856 字节，SHA-256 `473b63803b03ee6ec1666114de3981f810c2aba180533aa06c0c70a5dec9e720`。读取数值前按示例冻结首 3% 作为实测力窗口，即 \([0,30)\) ms。相邻 \([30,60)\) ms 作为输出窗口，统计加速度 RMS 及同时力峰值。保留全部五段。复用作者溢出及双击诊断并另列质量字段。作者说明第 0 段的力被人为设成溢出，第 2 段为双击。解析有两项格式修正，数值行省略 `Comment`，两路 `X0` 一致但可能非零。修正发生在输出统计产生前，锁定窗口与规则未改。[作者质量诊断](https://github.com/ladisk/pyFRF/blob/eef783fca2a44812c4844d762db492520fa7c8eb/pyFRF.py#L1130-L1206)

## 复算结果与证据限制

| 段（零起算） | 早期记录力峰 N | 早期绝对力积分 N·s | 晚期加速度 RMS m/s² | 晚期记录力峰 N | 质量标记 |
|---|---:|---:|---:|---:|---|
| 0 | 2000.067 | 0.145251 | 2.545903 | 0.385264 | 力溢出 |
| 1 | 176.601 | 0.040049 | 2.721860 | 0.419298 | — |
| 2 | 185.307 | 0.049303 | 3.192536 | 0.435799 | 双击 |
| 3 | 170.294 | 0.038361 | 2.643168 | 0.441987 | — |
| 4 | 153.687 | 0.034725 | 2.240359 | 0.436315 | — |

全部五段都能配对，力与加速度窗均覆盖各 1,536 点。加速度无溢出标记。第 0 段峰值及积分属于被改动的记录，不能估计其实际力。第 2 段的双谱比为 0.048636，超过预定 0.001。后窗仍有小幅力读数，未独立证明输出窗已完全无施力。同一粗位置的五次记录包含几个不同细输入和测量异常，后续输出也有差异。五次为手工施力，同一设施的描述性轨迹未提供外部随机路线、相同初态或独立重放，因此不作力与位移／加速度的因果增量或跨层解释。

此资料把上一包的送达观测推进到共时的两种独立物理量，并展示为什么失败标记需进入共同回放的完整分母。下一步要找到按独立随机路线指定相同细输入、同时保存标称输入和送达传感量、用另一组由校准驱动器实现同波形，还要有背景复位和后续输出窗口校准。普通共同响应预测在这些配对条件下相容，同层校准只准阈值内的偏差。候选反馈解释需要预定独立候选设值、增量和观察时限。没有此类赋值，本次结果只用于评估实际接口可测性。

## 可复验输入与程序

锁 SHA-256 `7971add866c9394191bcd84f417c59a6cda1a446e1d60e070d5d29ef1542c090`，脚本 SHA-256 `c2b83df3438c2d17ecaaa66fc7d49222828c12aac854b9cc98ae38a2189a1ab9`，输出 CSV SHA-256 `1a5d592f8949b2a1c8c058dd5d1e16416f3bba19f0d7fa95c86dab5d336bac79`。用 Python 3.12.14 和 NumPy 2.3.5。标准库实现交叉核对五项力峰和晚期加速度 RMS，其中以 `math.fsum` 求 RMS。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/ladisk/pyFRF/12de2021932ccbb316a84b61decc29835223662b/data/impact2_response0.lvm' -o impact2_response0.lvm
python3 -E replay.py impact2_response0.lvm > outcomes.csv
sha256sum LOCK.md replay.py outcomes.csv
~~~

~~~text
# LADISK hammer follow-through replay

Frozen before decoding any signal samples. Use all five LabVIEW segments in file order, numbered 0–4. The fixed course is the same declared excitation and response placement, as described in cells 35–57 of the author Showcase. Archive commit 12de2021932ccbb316a84b61decc29835223662b, SHA-256 473b63803b03ee6ec1666114de3981f810c2aba180533aa06c0c70a5dec9e720. Verify all five headers independently declare simultaneous sampled force (N) and acceleration (m/s²), 51,200 samples and interval 1/51,200 seconds in both channels, index from segment-relative 0. Keep 5/5 and report any data-quality indicators without using them for inclusion.

Use raw recorded values. The author Showcase uses force window 0.03 of the record, here 1,536 samples and [0,30) ms. In that window report maximum absolute force, its earliest peak time, and rectangular-rule absolute impulse (sum of |force| times 1/51,200). Response uses adjacent equal-length [30,60) ms, fixed before decoding. In that window report raw acceleration RMS, maximum absolute acceleration, and maximum absolute concurrent force as a diagnostic for residual load. No alignment, baseline subtraction, filtering, refitting, threshold selection from responses, or outlier deletion. Report finite displayed ranges only and do not compute p-values or cause effects. The record has no independently assigned waveforms, comparable reset criterion, or path assignment. The author notes force overflow was manually introduced in segment 0 and a double impact in segment 2, so archived peaks do not establish actual unclipped forces in flagged segments. Later windows also need not be free of residual force.

For each complete 51,200-sample force and acceleration channel, report count of samples attaining its maximum absolute value and flag overflow at three or more, as specified by Showcase. For force, implement the pyFRF v1.5.1 spectral flag (same Showcase bytes as this data commit): first rFFT, discard bins 0–9, form one-sided PSD using the published scaling; second rFFT of this PSD, square via the published scaling; boundary at floor(0.01 times its length); flag when the ratio of the trailing maximum to the leading maximum exceeds 0.001. Report each flag even when another flag is set, and leave all five observations in denominator. The v1.6.0 host module is a shim, so the pinned historical v1.5.1 source supplies the explicit diagnostic formula. The later response window is our descriptive definition and does not reproduce the author frequency-response estimator.
~~~

~~~python
from collections import Counter
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import csv
import sys

import numpy as np

SOURCE_SHA256 = "473b63803b03ee6ec1666114de3981f810c2aba180533aa06c0c70a5dec9e720"
SAMPLE_RATE = 51_200
WINDOW = 1_536
HEADER_END = "***End_of_Header***"
COLUMNS = ["X_Value", "Force (Trigger)", "Acceleration (Trigger)", "Comment"]


def read_recordings(raw):
    lines = iter(raw.decode("ascii").splitlines())
    assert next(lines).split("\t")[0] == "LabVIEW Measurement"
    for line in lines:
        if line.split("\t", 1)[0] == HEADER_END:
            break

    for line in lines:
        if not line.strip():
            continue
        assert line.split("\t")[0] == "Channels"
        assert line.split("\t")[1] == "2"
        metadata = {}
        for line in lines:
            name, *fields = line.split("\t")
            if name == HEADER_END:
                break
            metadata[name] = fields
        assert next(lines).split("\t") == COLUMNS
        assert metadata["Samples"][:2] == [str(SAMPLE_RATE)] * 2
        assert metadata["Y_Unit_Label"][:2] == ["Newtons", "m/s^2"]
        assert metadata["X_Dimension"][:2] == ["Time", "Time"]
        # X0 is the recording offset, shared by both channels.
        assert Decimal(metadata["X0"][0]) == Decimal(metadata["X0"][1])
        assert [Decimal(x) for x in metadata["Delta_X"][:2]] == [
            Decimal(1) / SAMPLE_RATE
        ] * 2
        assert metadata["Date"][0] == metadata["Date"][1]
        assert metadata["Time"][0] == metadata["Time"][1]
        timestamp = metadata["Date"][0] + "T" + metadata["Time"][0]
        channels = np.empty((SAMPLE_RATE, 2))
        for index in range(SAMPLE_RATE):
            row = next(lines).split("\t")
            # Numeric records omit the Comment field shown in the header.
            assert len(row) == 3 and not row[0]
            channels[index] = float(row[1]), float(row[2])
        assert np.isfinite(channels).all()
        yield timestamp, channels[:, 0], channels[:, 1]


def largest_magnitude_count(signal):
    magnitudes = np.abs(signal)
    return int(np.count_nonzero(magnitudes == magnitudes.max()))


def double_impact_ratio(force):
    spectrum = np.fft.rfft(force)[10:]
    psd = (2 / SAMPLE_RATE) * np.real(spectrum * np.conj(spectrum)) / len(force)
    spectrum_of_psd = np.fft.rfft(psd)
    second_psd = (2 / SAMPLE_RATE) * np.real(
        spectrum_of_psd * np.conj(spectrum_of_psd)
    ) / len(psd)
    cut = int(0.01 * len(second_psd))
    main = second_psd[:cut].max()
    assert main > 0
    return float(second_psd[cut:].max() / main)


def main(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == SOURCE_SHA256
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow([
        "segment", "recorded_start", "force_peak_N", "force_peak_ms",
        "abs_impulse_Ns", "late_acc_rms_m_s2", "late_acc_peak_m_s2",
        "late_force_peak_N", "force_max_abs_count", "acc_max_abs_count",
        "force_overflow", "acc_overflow", "double_impact_ratio", "double_impact",
    ])
    flags = Counter()
    seen = 0
    for number, (timestamp, force, accel) in enumerate(read_recordings(raw)):
        seen += 1
        early = np.abs(force[:WINDOW])
        late_accel = accel[WINDOW:2 * WINDOW]
        force_count = largest_magnitude_count(force)
        accel_count = largest_magnitude_count(accel)
        ratio = double_impact_ratio(force)
        bad_force, bad_accel, double = force_count >= 3, accel_count >= 3, ratio > 0.001
        flags.update({
            "force_overflow": bad_force, "acc_overflow": bad_accel,
            "double_impact": double, "any": bad_force or bad_accel or double,
        })
        writer.writerow([
            number, timestamp, f"{early.max():.9g}",
            f"{int(early.argmax()) * 1_000 / SAMPLE_RATE:.9g}",
            f"{early.sum() / SAMPLE_RATE:.9g}",
            f"{np.sqrt(np.mean(late_accel ** 2)):.9g}",
            f"{np.abs(late_accel).max():.9g}",
            f"{np.abs(force[WINDOW:2 * WINDOW]).max():.9g}", force_count, accel_count,
            int(bad_force), int(bad_accel), f"{ratio:.9g}", int(double),
        ])
    assert seen == 5
    print(f"retained={seen}/5 quality_flags={dict(flags)}", file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
~~~
