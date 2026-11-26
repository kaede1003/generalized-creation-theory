# 目标 3 · 精密转镜粗标签与实际位移的留出复算

从 `a8f4586` 接续。共同回放检验需要在同类粗设值下识别可进入输出的普通细记录。本包取一个已知同层的真实装置作正对照，检验现有波形记录对独立位移读出的预测力，并检查何处仍缺独立核验。[多路线共同回放](2026-11-26-WP-T3-SHARED-REPLAY-CALIBRATION.md)

## 原件与读数

CubeSpec 精密转镜台架以三个压电执行器的电压驱动为输入，以三个不同位置的实测位移为输出。作者以 6,400 Hz 采样、每周期 8,192 点，每个 100、200、300 mV 名义激励档各有九种相位实现，每种舍弃首周期后保留两个周期。每档以两组正交块的六实现作训练，以另一个正交块的三实现测试。作者说明 SCADAS 产生电压并经十倍放大。档案有配对 `u`、`y`，原件没有独立的放大后电压监测字段，方案也未明确说明保存的 `u` 在放大器哪一侧量得。[作者说明](https://github.com/merijnfloren/fsm-benchmark-data/blob/9389f33c0ee83d549c8c3a82fcb330ca706ab9e0/README.md) · [作者协议，第 9/21 张图](https://github.com/merijnfloren/fsm-benchmark-data/blob/9389f33c0ee83d549c8c3a82fcb330ca706ab9e0/docs/MFloren_20260416_NLB_presentation.pdf#page=13)

[固定 NPZ](https://raw.githubusercontent.com/merijnfloren/fsm-benchmark-data/9389f33c0ee83d549c8c3a82fcb330ca706ab9e0/data/combined_data.npz) 为 19,532,226 字节，SHA-256 为 `bdf6004da1342a8746e51580a57b5ddb8ac400ac5caa48368719c33cbb0ef505`。首次加载位移值前只检查成员、形状和协议，冻结比较方案，SHA-256 为 `c59a5e521d32a81d4564d4700c7a613dd2a54363a30e74de7725f7329ef69458`。档案及锁未提交到仓库。各名义档分别拟合。每段每通道扣去周期均值，粗模型只用该档训练位移的逐时刻均值。细模型用同档配对数据按频点最小二乘拟合三路波形到三路位移，按锁内的奇异值准入规则保留频点，再在作者整组留出的相位和周期上预测。不根据留出输出改变准入、参数或统计量。锁定的数值准入覆盖 4,096 个非直流频点，作者报告的物理激励上限为 3,000 Hz。数值准入计数只代表记录矩阵达到阈值。

本轮另核查 UCI 的 `Gas Sensor Array Under Dynamic Gas Mixtures` 数据集页和元数据 API，均返回 HTTP 403，原始通道及可重复制备字段未核实。依赖气流控制标签的材料仍需同时有实际送达的独立流量或浓度、配对输出及另组固定细输入校准。此处留在已查来源登记。装置线接着用新的实测力通道核对送达，避免重搜前述来源。[UCI 来源](https://archive.ics.uci.edu/dataset/322/gas+sensor+array+under+dynamic+gas+mixtures)

## 实际复算

下表均按每档留出读数的总体 RMS 归一化。输入重复差使用输入自身 RMS。结果包含每档三个留出相位、每相位两周期、每周期三读出，无结果型剔除。

| 名义档 | 粗模型误差 | 细模型误差 | 细模型降低的平方误差 | 同相位重复输入差 | 同相位重复位移差 | 不同相位位移差 |
|---|---:|---:|---:|---:|---:|---:|
| 100 mV | 1.081971 | 0.055965 | 99.7324% | 0.000377 | 0.008854 | 1.380668–1.424604 |
| 200 mV | 1.054281 | 0.044588 | 99.8211% | 0.000198 | 0.008625 | 1.338710–1.429075 |
| 300 mV | 1.078484 | 0.042005 | 99.8483% | 0.000134 | 0.008366 | 1.310027–1.548075 |

对该台架的留出块，普通细波形模型比只给名义激励档的模型预测误差更小。同一档内改相位的位移差远大于同相位两个周期的差。此处检验的是粗标签是否足够描述实际记录中的波形响应，基准只包含粗标签和采样位置。相位、采样点与两个技术周期受共同块结构约束，故只报告该有限档案的描述性差值，无推断性显著性检验。档案没有候选高层干预或随机物理路线，也未提供实际送达的独立外部监测，因而不能拿模型残差检验目标 3 的物理归因。

同层竞争预测应在额外独立测得的送达细波形和背景固定时保持共同响应。含反馈解释须事先给出候选状态被独立改变后会额外改变哪项位移或其他输出。最少同步采集分配及失败、放大器后的实际波形、配对位移、独立细波形回放和可核验的候选操作。若无法隔离普通旁路，保留相应的概率外侧区间。

## 复验

原始参数和 Python 如下。用 NumPy 2.3.5，两次复算到表中精度一致。将锁块存为 `fsm-lock.txt`，脚本块存为 `replay_fsm.py`。

~~~bash
curl -fLsS 'https://raw.githubusercontent.com/merijnfloren/fsm-benchmark-data/9389f33c0ee83d549c8c3a82fcb330ca706ab9e0/data/combined_data.npz' -o fsm.npz
sha256sum fsm.npz fsm-lock.txt
python3 -E replay_fsm.py fsm.npz
~~~

~~~text
FSM bench archive bdf6004da1342a8746e51580a57b5ddb8ac400ac5caa48368719c33cbb0ef505
Only NPZ metadata and author protocol inspected before locking, no y values loaded.
100, 200, 300 mV nominal labels; fit each separately using author train split only.
Every time record 8192 samples at 6400 Hz, three input and three output channels.
Mean-center each full period per channel (DC excluded). Use both saved periods.
Coarse model: time-indexed mean of all train output periods and realizations at same amplitude.
Fine model: independent complex least squares from all train logged input to output at each FFT bin.
Use each training realization-period as a fit row; this supplies no independence for inference.
Set coefficients to zero if largest singular value is below 1e-8 times the maximum largest singular value in that train amplitude, or its ratio s_min/s_max falls below 1e-6. No held-out fitting or selection.
Compare test predictions in RMS normalized by RMS of all held-out centered displacement across times, sensors, realizations and periods of each level. Report both normalized errors and fraction of squared error saved vs coarse.
Report relative RMS across the two periods within the same test realization, for both input and output, with respective test RMS denominators. Also compare y across the three test phase pairs within level using first period only and the same y denominator.
Require finite and paired arrays with author axis sizes. No observations excluded by output values. Periods, sensors and phase realizations in one orthogonal block are not independent tests. Use no significance tests.
This archive only checks a logged waveform positive control with geographically local piezo drive, candidate mechanism and independent actual-voltage/route monitor absent.
~~~

~~~python
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

import numpy as np

archive = Path(sys.argv[1])
assert sha256(archive.read_bytes()).hexdigest() == 'bdf6004da1342a8746e51580a57b5ddb8ac400ac5caa48368719c33cbb0ef505'


def rms(array):
    return np.sqrt(np.mean(array**2))


def load_periods(data, name, realizations):
    a = data[name]
    assert a.shape == (8192, 3, realizations, 2)
    assert np.isfinite(a).all()
    return a - a.mean(axis=0, keepdims=True)


def frequency_rows(periods):
    return np.fft.rfft(periods, axis=0).transpose(0, 2, 3, 1).reshape(4097, -1, 3)


with np.load(archive, allow_pickle=False) as data:
    for amplitude in (100, 200, 300):
        u_train = load_periods(data, f'u_{amplitude}mV_train', 6)
        y_train = load_periods(data, f'y_{amplitude}mV_train', 6)
        u_test = load_periods(data, f'u_{amplitude}mV_test', 3)
        y_test = load_periods(data, f'y_{amplitude}mV_test', 3)
        inputs, outputs = frequency_rows(u_train), frequency_rows(y_train)
        singular = np.linalg.svd(inputs, compute_uv=False)
        largest = singular[:, 0]
        active = (largest >= 1e-8 * largest.max()) & (singular[:, -1] >= 1e-6 * largest)
        assert active.any()
        fit = np.zeros((4097, 3, 3), dtype=complex)
        fit[active] = np.linalg.pinv(inputs[active], rcond=1e-6) @ outputs[active]
        test_prediction = frequency_rows(u_test) @ fit
        predicted = np.fft.irfft(test_prediction.reshape(4097, 3, 2, 3), axis=0).transpose(0, 3, 1, 2)
        coarse = y_train.mean(axis=(2, 3), keepdims=True)
        scale = rms(y_test)
        coarse_error = rms(coarse - y_test) / scale
        fine_error = rms(predicted - y_test) / scale
        repeat_u = rms(u_test[..., 0] - u_test[..., 1]) / rms(u_test)
        repeat_y = rms(y_test[..., 0] - y_test[..., 1]) / scale
        phase = [rms(y_test[:, :, a, 0] - y_test[:, :, b, 0]) / scale
                 for a, b in combinations(range(3), 2)]
        saved = 1 - (fine_error / coarse_error)**2
        print(f'{amplitude} mV, bins={active.sum()}, coarse={coarse_error:.6f}, fine={fine_error:.6f}, '
              f'squared_saved={saved:.6f}, input_repeat={repeat_u:.6f}, output_repeat={repeat_y:.6f}, '
              f'phase_pairs={min(phase):.6f}--{max(phase):.6f}')
~~~
