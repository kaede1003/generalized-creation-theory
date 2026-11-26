# WP-N3 带误差的单调输入表（GCT-T134）

在预序 \(P\) 上，令 \(f:P\to[0,1]\) 为候选单调概率表。有限实测集合 \(M\) 在每一点 \(i\) 给出有效区间 \([l_i,u_i]\)。存在同时相容的 \(f\)，当且仅当

\[
\forall i,j\in M,\qquad i\le j\Longrightarrow l_i\le u_j.
\]

记 \(L(x)=\max(\{0\}\cup\{l_i:i\in M,\ i\le x\})\)，\(U(x)=\min(\{1\}\cup\{u_j:j\in M,\ x\le j\})\)。相容时两表都能完整满足所有测量，每张候选表在每一点夹在其间。对单个查询点 \(x\)，区间内的任意值都可通过两表的同系数凸组合达到，端点重合时取下界表。判据只要求实测集合有限，允许完整预序是无限的。给多个查询同时指定值，应把它们加入为退化测量区间并重查序约束。同一位置的多个约束先求交。[Lean 定理](../GCT/Causality/IntervalInputIdentification.lean)

如果在早输入的下界为 \(3/5\)，晚输入的上界为 \(2/5\)，即使两个区间各自有效也无相容表。不可比较的单点观测对另一点可以完全没有约束。空观测留下 \([0,1]\)。精确输入 1 处测得概率为一时，单调表在输入 2 也取一。去掉单调前提后须分别评估这些读出。[正反例](../Examples/IntervalInputIdentification.lean)

这些区间是相对于已给约束的精确范围。若设计识别了实际施加 \(i\) 的响应，可把 \(f(i)\) 定义为固定背景下的干预概率。观察记录可用另一张描述性概率表。若输入来自有限样本的区间，整体置信保证需要所有输入区间的同时覆盖。下面的实例只把档案覆盖与可能截尾转成确定性区间。

## 冥想探针的计时查询

对同一固定的 983 个首题探针，使用严格晚于首题、早于下一首题的首条已标注应答。先固定以 5 秒和 10 秒为锚点，7.5 秒留待直接核对。三个时间均小于最短可见相邻首题间隔 16.05078125 秒。假设完整窗口内应答事件标注完整，窗口观察到该时点且无应答即可判零。40 个末次窗口单列，若此前未记录到应答，保守地留为未知。按这个规则，983 个探针中已见应答数为 \(k\)、未知数为 \(m\) 时，档案频率落在 \([k/983,(k+m)/983]\)。[固定数据版本](2026-11-26-CONTROLLED-TRACE-DATA-RECON.md#冥想中的听觉提问与应答) · [覆盖核对](2026-11-26-WP-N2-MEDITATION-PROBES.md)

| 时点 | 已记录应答 | 未知 | 描述区间 |
| --- | ---: | ---: | --- |
| 5 秒 | 824 | 11 | \([824,835]/983\) |
| 7.5 秒 | 948 | 7 | \([948,955]/983\) |
| 10 秒 | 973 | 2 | \([973,975]/983\) |

单调性来自计时。若一个探针在较早时点已有应答，延长查询时间仍保持这一事件。仅从 5 秒和 10 秒的区间，T134 给出 7.5 秒的允许范围 \([824,975]/983\)。直接核对 7.5 秒记录后得到更窄的 \([948,955]/983\)。Lean 算例以半秒为整数时间单位核对这两个锚点的精确数学上、下界。其锐性覆盖所有满足两锚点约束的单调实值表。真实档案的频率还落在 \(1/983\) 的格点上，额外记录可以进一步收紧。以上是同批档案的描述约束，与个体间比较和总体置信区间分别处理。题目编码和视作心理真值的测量仍需另行标定。[区间算例](../Examples/IntervalInputIdentification.lean)

## 复算入口

在 OpenNeuro 的固定检出上运行下面的输入。第一份程序用十进制事件时点，独立复核用 256 Hz 整数事件样本，两者在 5、7.5、10 秒的计数一致。事件文件清单摘要在程序内核对。

```bash
git clone --depth 1 --branch 1.1.1 https://github.com/OpenNeuroDatasets/ds001787.git
test "$(git -C ds001787 rev-parse HEAD)" = ffbea891000d0d2b81f8780e57def420e4cb01a7
python3 -E horizon_bounds.py ds001787
```

将下方代码保存为 `horizon_bounds.py`。输入 SHA-256 为 `d1e20d4082b8268269b2e031f9de1cfd581909a1ff4ee2c9aed135fee3b9e530`。

~~~python
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import csv
import sys

root = Path(sys.argv[1])
horizons = (Decimal("5"), Decimal("7.5"), Decimal("10"))
files = sorted(root.glob("sub-*/ses-*/eeg/*_task-meditation_events.tsv"))
manifest = sha256()
windows = 0
observed, unknown = Counter(), Counter()
for path in files:
    digest = sha256(path.read_bytes()).hexdigest()
    manifest.update(f"{digest}  {path.relative_to(root).as_posix()}\n".encode("ascii"))
    with path.open(newline="") as stream:
        rows = [(r["trial_type"], Decimal(r["onset"]))
                for r in csv.DictReader(stream, delimiter="\t")]
    assert all(a[1] < b[1] for a, b in zip(rows, rows[1:]))
    probes = [i for i, (label, _) in enumerate(rows) if label == "stimulus"]
    for shift, start in enumerate(probes):
        terminal = shift + 1 == len(probes)
        end = len(rows) if terminal else probes[shift + 1]
        onset = rows[start][1]
        duration = None if terminal else rows[end][1] - onset
        first_response = next(
            (time - onset for label, time in rows[start + 1:end] if label == "response"),
            None,
        )
        windows += 1
        for horizon in horizons:
            if first_response is not None and first_response <= horizon:
                observed[horizon] += 1
            elif duration is None or duration <= horizon:
                unknown[horizon] += 1
assert windows == 983
assert manifest.hexdigest() == "07b496efb99108e62fe8340a40e660e14386c1b2600dee8190d2beb4d75e0465"
bounds = {h: (Fraction(observed[h], windows),
              Fraction(observed[h] + unknown[h], windows)) for h in horizons}
for h, (lo, hi) in bounds.items():
    print(h, "observed response", observed[h], "unknown", unknown[h],
          "bounds", lo, hi)
assert bounds[horizons[0]][0] <= bounds[horizons[1]][0]
assert bounds[horizons[1]][1] <= bounds[horizons[2]][1]
~~~

## 独立 Lean 验收输入

向 `lake env lean --stdin -DwarningAsError=true` 传入以下内容。输入 SHA-256 为 `15d2eb5a29c921a4b8340427809f0195dd79f40517d666098e7d5c340de45cd0`。五条断言覆盖空测量、重合端点、精确零值、联合矛盾与不可比较测量。主算例另涵盖精确真值及两个实测锚点。

~~~lean
import Examples.IntervalInputIdentification

open GCT.Causality.IntervalInputIdentification
open GCT.Examples.IntervalInputIdentification

example (query : ℕ) (value : ℝ) (nonnegative : 0 ≤ value) (bounded : value ≤ 1) :
    ∃ table : ℕ → ℝ, CompatibleIntervalInputTable ∅ (fun _ => 2) (fun _ => -1) table ∧
      table query = value := by
  have endpoints := empty_measurements_have_unit_envelope query (fun _ => 2) (fun _ => -1)
  apply (intervalInput_value_exists_iff (measured := (∅ : Finset ℕ))
    (by simp [ValidInputIntervals]) (by simp [OrderConsistentInputIntervals]) query value).2
  rw [endpoints.1, endpoints.2]
  exact ⟨nonnegative, bounded⟩

example : ∃ table : ℕ → ℝ, CompatibleIntervalInputTable {0}
    (fun _ => 1/2) (fun _ => 1/2) table ∧ table 0 = 1/2 := by
  have valid : ValidInputIntervals ({0} : Finset ℕ) (fun _ => 1/2) (fun _ => 1/2) := by
    intro i hi
    norm_num
  have order : OrderConsistentInputIntervals ({0} : Finset ℕ) (fun _ => 1/2) (fun _ => 1/2) :=
    fun _ _ _ _ _ => le_rfl
  exact (intervalInput_value_exists_iff valid order 0 (1/2)).2
    ⟨intervalInputLower_le_iff.mpr ⟨by norm_num, fun _ _ _ => le_rfl⟩,
      le_intervalInputUpper_iff.mpr ⟨by norm_num, fun _ _ _ => le_rfl⟩⟩

example (table : ℕ → ℝ)
    (compatible : CompatibleIntervalInputTable {2} (fun _ => 0) (fun _ => 0) table) :
    table 1 = 0 := by
  have measured := (compatible.2.2 2 (by simp)).2
  exact ((compatible.1 (by decide : (1 : ℕ) ≤ 2)).trans measured).antisymm
    (compatible.2.1 1).1

example : ¬ ∃ table : ℕ → ℝ, CompatibleIntervalInputTable ∅ (fun _ => 0) (fun _ => 1) table ∧
    table 0 = 1 ∧ table 1 = 0 := by
  rintro ⟨table, compatible, later, earlier⟩
  have ordered := compatible.1 (by decide : (0 : ℕ) ≤ 1)
  rw [later, earlier] at ordered
  norm_num at ordered

example (l u : ℕ × ℕ → ℝ) : intervalInputLower {(1, 0)} l (0, 1) = 0 ∧
    intervalInputUpper {(1, 0)} u (0, 1) = 1 :=
  incomparable_measurement_does_not_constrain_query l u
~~~

## 冻结验收

从固定证明树 `2546f3adad8fc12f2271b63279e662725f726a50` 归档。Lean 4.19.0 配合清单锁定的 9 个依赖，从空项目构建目录重建 327 个项目模块，构建产物和源码模块清单一致。五条独立断言全部通过。全库 5,758 个项目声明的传递依赖并集审计通过，新核心另逐条检查了 29 个声明。独立审阅核对了等价输入、精确布尔标签及多查询相容性。初筛报告中的两套数据脚本也从固定版本复算，并分别验证了拒绝损坏归档或篡改元数据。
