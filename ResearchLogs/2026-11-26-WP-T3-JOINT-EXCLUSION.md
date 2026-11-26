# 目标 3 的续验 · 联合记录能否排除同层机制

从 `c2fb607` 接续。上一轮 WP-N1 的 IBL 试次能确认控制器时序，实际刺激和反馈送达仍各缺独立记录。T129 给出中介代理与端到端风险差的区间，T130 给出能复制匹配回放的同层机制。本轮选定一个返回环节，检验在固定低层输入时，核实的候选中介写入能否改变下一低层读出。需要两臂的同试次联合记录来进一步检验路径排除条件。[上一包的重启条件](2026-11-26-WP-N1-IBL-TIMELINE.md#匹配回放与重启条件) · [T129](2026-11-26-WP-F2-PROXY-AND-ROBUST-INTERVAL.md) · [T130](2026-11-26-WP-F3-MATCHED-FEEDBACK.md)

## 数据核查前固定的预测

固定可核验的低层背景和实际低层输入。随机分配写入请求 \(Z=0,1\)，匹配假操作和普通设备通道。每条分配记录实际中介 \(M\) 与预定时限内的低层二值输出 \(Y\)。记两臂四格为 \(p_z(m,y)\)。先锁定一个独立估计的例外比例上界 \(e\)，涵盖任一臂的旁路、写入或核验失败。两臂来自同一潜在试次总体。若两个监测器能覆盖预定例外，使用两臂例外率上界之和并截到一作为保守 \(e\)。只有一个监测通道或监测覆盖未知时保留限制。

| 限定解释 | 干净试次的预测 | 可反驳的联合记录 |
| --- | --- | --- |
| **同层机制 S。** 固定低层状态和命令后，只改变隔离的 \(M\) 对 \(Y\) 无效。 | 两个请求臂的潜在输出相同，允许实际 \(M\) 写入失效。 | \(\Delta=|P(Y=1\mid Z=1)-P(Y=1\mid Z=0)|\) 超过 \(e\) 时，与这类同层机制不相容。 |
| **跨层返回 H。** 实际 \(M\) 可以改变 \(Y\)，同一潜在试次类型在两臂使用同一返回函数。 | 若两臂实际 \(M\) 相同，同一类型的 \(Y\) 必相同。允许写入未到达及任意响应异质性。 | \(D=\max(0,\max_{m,y}\{p_0(m,y)+p_1(m,1-y)-1\})\) 超过 \(e\) 时，与纯中介返回不相容。 |

若独立核实写入有效、\(\Delta>e\)、\(D\le e\)，可以排除 S，H 保留为相容解释。若 \(D>e\)，两种限定解释均需修订。若二者均在上界内，两种解释对这些资料仍相容。H 若另有同总体、单调且已校准的最低效应预测，也应检验该下界，避免把任何零效应都视为 H 的支持。上界和效应作统计比较时须给全部相关格与校准误差同时有效的区间。锁定记录的 SHA-256 为 `0fac18e9dd814fcddee6c1c985e244a6ad0545d9226403a075cbfe65654ad99f`。[两级单调效应的既有条件](2026-11-26-WP-F1-TWO-STAGE-FEEDBACK.md)

要给 \(M\) 的物理层级归因，还需独立定义怎样测量与隔离这一层。若一个同层隐藏坐标能复制所有允许的写入、监测与结果，即使 S 被排除，也仍有同层竞争解释。当前判断只涉及这个返回环节。

## 现实资料的验收结果

### 新的实时与假反馈资料

Schneider 等的 OpenNeuro `ds002034` v1.0.3 是预先随机排列两种顺序的单盲 EEG 真反馈／假反馈交叉实验。固定提交 `6abfa95617407c878b18b276eafa773ada07a03a`。14 名参与者均有两种模式，发布记录的首种模式各为 7 人。核对全部 55 个在线事件表。真实反馈 27 个运行、1,080 个试次，假反馈 28 个运行、1,120 个试次。发布说明的每人每模式两次运行总共对应 56 个运行，Git 树少一个真实反馈运行。可见试次的注视、提示、目标、结束时点全部按序。把两种应答标记仅合并为事件覆盖，分别有 1,071 与 1,112 个试次。这里的计数只用于时序核验，独立单位是参与者。[协议](https://github.com/OpenNeuroDatasets/ds002034/blob/6abfa95617407c878b18b276eafa773ada07a03a/README#L7-L13) · [固定版](https://github.com/OpenNeuroDatasets/ds002034/tree/6abfa95617407c878b18b276eafa773ada07a03a) · [事件字典](https://github.com/OpenNeuroDatasets/ds002034/blob/6abfa95617407c878b18b276eafa773ada07a03a/sub-01/ses-03/eeg/sub-01_ses-03_task-onlinereal_run-02_events.json)

事件表记录分组和时序，未记录每次实际送达的完整显示值、隔离写入的实际 \(M\) 及旁路监测。换反馈策略会同时改变显示与参与者获得的信息。它只形成反馈策略的比较，无法核验本轮所需的隔离写入。核对的 EDF 路径为 annex 指针，已探查的官方与 S3 数据入口返回 HTTP 403，当前只验收事件表。检验本轮假说需要另外取得 EEG／实际反馈显示和隔离监测，并核对缺失运行。55 个在线事件文件按路径登记的 SHA-256 清单为 `7372096f50d7fa1e8bc990615f88f750951f312671b344df6649da47bf2276f8`。

### 普通机制的联合格实测复算

Arceneaux、Gerber 与 Green 的 2002 年电话动员试验可核查随机分配、项目通话接触及行政投票记录。事前固定使用有公开电话号码的家庭代表，\(Z\) 为本项目电话动员的分配，\(M\) 为按电话记录听完脚本并作出应答，\(Y\) 为行政记录的投票。用论文公布的州与选区竞争度四个随机化分层。数据固定在 Stanford 归档提交 `97a11199ba559f01c7b3803a1493ffa08631732e`。原始 DTA 字节 SHA-256 为 `96eb0b0958bf8acf3439f79d666a694d4238c8f4bedd9811c6e52947920830d3`。[论文](https://doi.org/10.1093/pan/mpj001) · [固定论文 PDF](https://github.com/gsbDBI/ExperimentData/blob/97a11199ba559f01c7b3803a1493ffa08631732e/Mobilization/matchingvexperimentpaper.pdf) · [原始发布数据](https://raw.githubusercontent.com/gsbDBI/ExperimentData/97a11199ba559f01c7b3803a1493ffa08631732e/Mobilization/RawData/ArceneauxGerberGreen_PA_2006_IA_MI_merge040504.dta)

以下每行按 \((M,Y)=00,01,10,11\) 计数，保留相应发布样本的全部分配。

| 分层 | 对照臂四格 | 电话臂四格 |
| --- | --- | --- |
| 密歇根，非竞争 | 565042，588030，0，0 | 4970，4474，2406，3122 |
| 密歇根，竞争 | 139896，177286，0，0 | 4377，4802，2190，3631 |
| 爱荷华，非竞争 | 34890，51041，0，0 | 3611，4479，2299，4611 |
| 爱荷华，竞争 | 99272，189891，0，0 | 3234，4982，1997，4787 |

发布样本共 1,905,320 个家庭代表。论文还记载 1,565 个有电话号码的代表所在县未提供相应记录，其中电话分配 28，对照 1,537。原始发布表中找不到这些结局，结论范围按发布覆盖。四个区块的处理分配数相近，但各区块对照样本差异很大。用发布家庭总数占比作两臂共同分层权重后，两臂投票率绝对差约 0.127 个百分点，\(D=0\)，每一层的 \(D\) 也为零。直接合并的两臂投票率绝对差约 3.645 个百分点，按两臂各自的分层构成计算。两组数字均为描述性复算。只用原始四格可以检查这个统计量；接触的时点、独立隔离上界及物理层级均需另行核验。本轮由此复算了普通机制上的联合格检查和分层影响。

另核对了 Hillstrom 邮件实验的固定加载器和字段字典。它记载随机分组和两周访问、转化的二值汇总，缺同试次中介先后时钟和独立旁路监测。选定男装邮件与无邮件两臂后尝试下载 gzip CSV，S3 原始下载返回 HTTP 403。该候选止于文档核查。[固定字段说明](https://github.com/maks-sh/scikit-uplift/blob/0038e659428f6e7a49b935b850651cd9a9db3f54/sklift/datasets/descr/hillstrom.rst) · [加载器](https://github.com/maks-sh/scikit-uplift/blob/0038e659428f6e7a49b935b850651cd9a9db3f54/sklift/datasets/datasets.py#L552-L569)

合格的跨层资料本轮未取得。现实验证的最低采集要求是完整分配清单及独立试次或聚类标识、同一时钟的实际低层输入与基线、随机写入请求、经独立传感器确认且先于输出的实际 \(M\)、预先固定的 \(Y\) 测量、匹配假操作、可计算 \(e\) 的旁路及失败监测、以及可独立复核的物理层级定义。保留全部失败和缺失。拿到这组字段后先复验第一阶段写入与监测的覆盖，再按锁定的终点比较两个下界。

## 数学边界与反例

将 \(p_0,p_1\) 看成同一潜在试次总体在两个请求下的四格边缘。选择任意联结 \((M_0,Y_0,M_1,Y_1)\)，允许各类型有各自响应函数。S 的例外是 \(Y_0\ne Y_1\)。相同 \(Y\) 的两臂各配到其共同质量，余下的质量正好是 \(\Delta\)。可在 \(Y\) 的每个配对内任意补全条件 \(M\) 边缘，因此 \(\Delta\) 是 S 的最少例外比例。

H 的例外是 \(M_0=M_1,\ Y_0\ne Y_1\)。除此之外，每对记录都可用同一潜在类型的返回函数实现。把四格记为 \(i=(m,y)\)，禁配列为 \(\sigma(i)=(m,1-y)\)。任一行和其禁配列的共同质量至少 \(p_0(i)+p_1(\sigma(i))-1\)，所以例外比例至少 \(D\)。

这个界可达到。若有正缺口，最多一对禁配行列和超过 1，因为四对的和一共为 2。把该对上的 \(D\) 单独送入一个例外格，剩余两臂总质量均为 \(1-D\)。该对余下的行列和为 \(1-D\)，其余每一对的行列和至多 \(1-D\)。若无正缺口，原四对各自也满足同样的界。对剩余边缘量作一次有限流量匹配。每行连到除自己禁配列以外的所有列。单行可容纳的列总量至少等于该行质量，任意至少两行的允许列并集包含全部列。因此所有行集合都满足加权 Hall 条件。按最大流最小割定理存在只走允许边的匹配，所有剩余质量均可实现且无需新增例外。零剩余质量也允许。于是 \(D\) 恰是 H 的最少例外比例。H 的例外事件包含于 S 的例外事件，故 \(D\le\Delta\)。两个最小值分别取于各自的可行联结。

| 合成对照 | \(p_0\) 四格 | \(p_1\) 四格 | \(\Delta\) | \(D\) |
| --- | --- | --- | --- | --- |
| 可经中介实现 | \((3,0,0,1)/4\) | \((2,0,0,2)/4\) | \(1/4\) | \(0\) |
| 必有额外路径或例外 | \((3,0,0,1)/4\) | \((0,2,2,0)/4\) | \(1/4\) | \(1/4\) |

两例的每臂 \(M\) 边缘和 \(Y\) 边缘都分别相同。在第二例中 \(p_0(0,0)+p_1(0,1)=5/4\)，所以纯中介返回至少需 \(1/4\) 例外。两例均可由四个等质量类型显式实现所列的最小值。若验收前独立证明 \(e\le 1/10\)，第一例排除 S、仍与 H 相容，第二例同时排除两类限定模型。这个 \(1/10\) 是算例阈值，任何真实系统的 \(e\) 都须用独立监测确定。

Lean 核验共同有限试次律上的两个必要不等式及具名四类型反例。锐性的上界使用上述有限匹配证明。另以全枚举核对总质量为 4 和 6 的所有整数联结，分别得到 3,876 与 54,264 张联结表，覆盖 1,225 与 7,056 个四格边缘对。两种边缘对的最小例外都与公式一致。此处的算例和证明只检验模型。[Lean 界限](../GCT/Causality/JointExclusionBounds.lean) · [Lean 算例](../Examples/JointExclusionBounds.lean)

## 现实记录复算

只需 OpenNeuro 的 Git 事件表和 Stanford 的发布数据。电话复算使用 Python 3 与 pandas 2.2.3。将下面两个 Python 块分别存成 `verify_neurofeedback.py` 与 `verify_gotv.py`。假反馈和真反馈的具体时标只用于验证字段覆盖；电话资料仅用于校验同层随机试验的四格计算。

~~~bash
git clone --depth 1 --branch 1.0.3 https://github.com/OpenNeuroDatasets/ds002034.git
test "$(git -C ds002034 rev-parse HEAD)" = 6abfa95617407c878b18b276eafa773ada07a03a
curl -fLsS 'https://raw.githubusercontent.com/gsbDBI/ExperimentData/97a11199ba559f01c7b3803a1493ffa08631732e/Mobilization/RawData/ArceneauxGerberGreen_PA_2006_IA_MI_merge040504.dta' -o gotv.dta
python3 -E verify_neurofeedback.py ds002034
python3 -E verify_gotv.py gotv.dta
~~~

### EEG 时序与文件覆盖

~~~python
from collections import Counter, defaultdict
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import csv
import sys

root = Path(sys.argv[1])
files = sorted(root.glob("sub-*/ses-*/eeg/*task-online*_events.tsv"))
manifest = sha256()
condition_counts = defaultdict(Counter)
first_session = {}
conditions_by_subject = defaultdict(set)
for path in files:
    mode = "real" if "task-onlinereal" in path.name else "sham"
    subject, session = path.relative_to(root).parts[:2]
    first_session[subject] = min(first_session.get(subject, (session, mode)), (session, mode))
    conditions_by_subject[subject].add(mode)
    manifest.update(
        f"{sha256(path.read_bytes()).hexdigest()}  {path.relative_to(root).as_posix()}\n".encode()
    )
    with path.open(newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        assert reader.fieldnames == ["onset", "duration", "event_value", "event_name"]
        rows = [(r["event_name"], Decimal(r["onset"])) for r in reader]
    assert all(t.is_finite() and t >= 0 for _, t in rows)
    assert all(t1 <= t2 for (_, t1), (_, t2) in zip(rows, rows[1:]))
    starts = [i for i, (name, _) in enumerate(rows) if name == "fixation_on"]
    assert len(starts) == 40
    counts = condition_counts[mode]
    counts.update(files=1, events=len(rows), trials=len(starts))
    for i, j in zip(starts, starts[1:] + [len(rows)]):
        span = rows[i:j]
        cue, = [t for label, t in span if label.startswith("cue_")]
        target, = [t for label, t in span if label.startswith("target_")]
        end, = [t for label, t in span if label == "trial_end"]
        assert rows[i][1] <= cue <= target <= end
        counts["response_marker"] += any(label.startswith("reaction_") for label, _ in span)
assert len(conditions_by_subject) == 14 and all(
    modes == {"real", "sham"} for modes in conditions_by_subject.values()
)
assert manifest.hexdigest() == "7372096f50d7fa1e8bc990615f88f750951f312671b344df6649da47bf2276f8"
print("First observed mode by participant", dict(Counter(mode for _, mode in first_session.values())))
for mode, counts in sorted(condition_counts.items()):
    print(mode, dict(counts))
~~~

### 电话试验四格与分层

~~~python
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys

import pandas as pd

path = Path(sys.argv[1])
assert sha256(path.read_bytes()).hexdigest() == "96eb0b0958bf8acf3439f79d666a694d4238c8f4bedd9811c6e52947920830d3"
columns = ["treatmen", "treat_real", "bad_county", "contact", "vote02", "state", "competiv"]
rows = pd.read_stata(path, columns=columns, convert_categoricals=False)
rows = rows.loc[rows["treatmen"].isin([0, 1, 2])]
assert len(rows) == 1905320 and (rows["bad_county"] == 0).all()
assert (rows["treat_real"] == (rows["treatmen"] > 0)).all()
assert rows[["contact", "vote02"]].isin([0, 1]).all().all()
strata = rows.groupby(["state", "competiv", "treat_real", "contact", "vote02"]).size()
standardized = [[F(0)] * 4 for _ in range(2)]

def bounds(a, b):
    return max(0, *(a[i] + b[i ^ 1] - 1 for i in range(4))), abs(b[1] + b[3] - a[1] - a[3])

for state in (0, 1):
    for competitive in (1, 2):
        arm_counts = [
            [int(strata.get((state, competitive, z, m, y), 0))
             for m, y in ((0, 0), (0, 1), (1, 0), (1, 1))]
            for z in (0, 1)
        ]
        weight = F(sum(map(sum, arm_counts)), len(rows))
        probabilities = [[F(n, sum(arm)) for n in arm] for arm in arm_counts]
        print(state, competitive, arm_counts, "D", bounds(*probabilities)[0])
        for z, arm in enumerate(probabilities):
            for i, p in enumerate(arm):
                standardized[z][i] += weight*p
for arm in standardized:
    print(tuple(float(p) for p in arm))
d, gap = bounds(*standardized)
print("D and absolute outcome gap", d, float(gap))
assert d == 0 and abs(float(gap) - 0.001267807690) < 1e-12

pooled = []
for z in (0, 1):
    arm = rows.loc[rows["treat_real"] == z, "vote02"]
    pooled.append(F(int(arm.sum()), len(arm)))
print("Unstratified absolute outcome gap", float(abs(pooled[1] - pooled[0])))
~~~


## 数学复验

将第一段存成 `verify_exact.py`，将第二段和第三段分别保存为仓库外的 `JointAcceptance.lean` 和 `JointAudit.lean`。从仓库根目录使用仓库固定的 Lean 工具链，仅构建新模块的目标，并检查新模块接入总导入后可用。

~~~bash
python3 -E /path/to/verify_exact.py
lake --no-cache build Examples.JointExclusionBounds
lake env lean --stdin -DwarningAsError=true < /path/to/JointAcceptance.lean
lake env lean --stdin -DwarningAsError=true < /path/to/JointAudit.lean
lake env lean GCT.lean -DwarningAsError=true
lake env lean Examples.lean -DwarningAsError=true
python3 -E scripts/check_lean_policy.py
~~~

### 整数联结穷举

~~~python
from fractions import Fraction
from itertools import product
from math import comb


def compositions(total, cells):
    if cells == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for tail in compositions(total - first, cells - 1):
                yield (first,) + tail


# Cell order is (M,Y) = 00, 01, 10, 11.
def predicted_counts(a, b):
    return (
        max(0, *(a[i] + b[i ^ 1] - sum(a) for i in range(4))),
        abs((a[1] + a[3]) - (b[1] + b[3])),
    )


def costs(joint):
    only_through_m = sum(joint[4*i+j] for i, j in product(range(4), repeat=2)
                         if i // 2 == j // 2 and i % 2 != j % 2)
    invariant_y = sum(joint[4*i+j] for i, j in product(range(4), repeat=2)
                      if i % 2 != j % 2)
    return only_through_m, invariant_y


def marginals(joint):
    return (
        tuple(sum(joint[4*i:4*i+4]) for i in range(4)),
        tuple(sum(joint[j::4]) for j in range(4)),
    )


for total in (4, 6):
    best = {}
    count = 0
    for joint in compositions(total, 16):
        count += 1
        key = marginals(joint)
        h, s = costs(joint)
        before_h, before_s = best.get(key, (total, total))
        best[key] = min(before_h, h), min(before_s, s)
    assert count == comb(total + 15, 15)
    assert len(best) == comb(total + 3, 3) ** 2
    assert all(cost == predicted_counts(*arms) for arms, cost in best.items())
    print(total, count, len(best))

base = (3, 0, 0, 1)
for arm, expected in [((2, 0, 0, 2), (0, 1)), ((0, 2, 2, 0), (1, 1))]:
    assert predicted_counts(base, arm) == expected
    assert sum(base[2:]) == 1 and sum(arm[2:]) == 2
    assert base[1] + base[3] == 1 and arm[1] + arm[3] == 2
    print("H and S minimum exceptions:", *(str(Fraction(c, 4)) for c in expected))
~~~

### 独立 Lean 输入

~~~lean
import Examples.JointExclusionBounds

open GCT.Entropy GCT.Causality.JointExclusionBounds

variable {Trial : Type*} {trials : Finset Trial}

example (law : Distribution trials) (left right : Trial → Bool × Bool)
    (h0 : predicateProbability law (fun t => left t = (true, true)) = 7 / 8)
    (h1 : predicateProbability law (fun t => right t = (true, false)) = 3 / 8) :
    1 / 4 ≤ predicateProbability law (exclusionViolation left right) := by
  have h := joint_arm_cells_le_one_add_exclusion_violation law left right true true
  change predicateProbability law (fun t => left t = (true, true)) +
      predicateProbability law (fun t => right t = (true, false)) ≤
    1 + predicateProbability law (exclusionViolation left right) at h
  rw [h0, h1] at h
  linarith

example (law : Distribution trials) (left right : Trial → Bool × Bool)
    (agree : ∀ t ∈ trials, (left t).2 = (right t).2) :
    predicateProbability law (fun t => (right t).2 = true) =
      predicateProbability law (fun t => (left t).2 = true) := by
  have h := abs_outlet_gap_le_exceptional law left right (fun _ => False)
    (fun t ht _ => agree t ht)
  have zero : predicateProbability law (fun _ => False) = 0 := by
    classical
    simp [predicateProbability]
  rw [zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
~~~

### 新声明的基础依赖

~~~lean
import Lean.Util.CollectAxioms
import Examples.JointExclusionBounds

open Lean

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut inspected := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    if modules[idx.toNat]! == `GCT.Causality.JointExclusionBounds ||
        modules[idx.toNat]! == `Examples.JointExclusionBounds then
      let deps ← collectAxioms decl
      for dep in deps do
        unless allowed.contains dep do
          throwError m!"{decl} depends on disallowed foundation {dep}"
      if let some (.thmInfo _) := env.find? decl then
        logInfo m!"{decl}: standard foundations {deps.toList}"
      inspected := inspected + 1
  if inspected == 0 then
    throwError "No declarations found in the target module."
  logInfo m!"Checked foundations of {inspected} target declarations."
~~~

编译、两项独立 Lean 输入和总导入入口均通过。两个新模块共 25 项声明（含生成声明），只依赖允许的 `propext`、`Quot.sound` 和 `Classical.choice`。独立复核确认了数学锐界和普通电话资料的分层表。以上检查只覆盖本轮验证范围。

## 下一步与停止点

只有取得同一试次的独立实际写入和输出记录、完整随机分配，以及可审计的例外监测上界，才重启这一环节的现实检验。首先以共同分层权重和实验独立单位构造联合格与联合不确定性区间。再比较 \(\Delta\)、\(D\) 与校准的 \(e\)。物理层级未能独立界定时，结论停留在可排除的特定机制。以上已核查资料只在缺失原件或字段有实质补充时重开。

### 数据核查前的锁定原文

~~~text
# T3 follow-on prediction lock
Baseline c2fb607, based on the WP-N1 restart condition and T112/T118/T129/T130. The selected unresolved question is a single returning link: can a verified isolated change of actual candidate mediator M change the next low-layer binary Y under matched low background?
Fix a low input, a resettable/predeclared context, and a randomized binary write request Z with the same nuisance stimulus/sham as far as observable. Record actual M and Y jointly on all assigned trials. Compare distribution p_z(m,y) within each arm. Use an independently bounded proportion e of trial types on which either arm may break its promised isolation/readout. An upper bound can be obtained from exhaustive arm-specific monitor failure bounds using their sum, provided monitor coverage and randomized assignment are checked.
Same-layer hypothesis S is an explicitly insensitive net outcome when only M is changed: Y_0=Y_1 on clean trials. It predicts |P(Y=1|Z=1)-P(Y=1|Z=0)|≤e. Cross-layer return hypothesis H allows a difference, but assumes that within each clean latent trial type Y_z=g(M_z), with the same return function in both arms. Thus M_0=M_1 with different Y values can only occur on exceptional types. In arm pairs check D=max(0,max_{m,y}(p_0(m,y)+p_1(m,1-y)-1)). H predicts D≤e. If H rather than S passes only under a known effective actual write, that rejects S at the chosen bound; physical-layer attribution also requires a separately demonstrated layer definition and isolation. An arbitrary local coordinate can still mimic the same mechanism.
Minimum data: complete assigned trial IDs and session/subject cluster; randomization source and arm log; actual low command/baseline/reset; requested write and independently verified actual M value on a clock preceding Y; Y raw and threshold fixed in advance; matched sham and independent monitors/all attempts for direct leakage and misreadout; instrument calibration and copyable sources. Fix signs, thresholds or explicit binary labels from the released protocol before opening outcomes. Uncertainty computed jointly across all used arm cells and monitor bounds; no trials dropped based on post-assignment success. Stop if no verified isolated actual M, uncertainty bound, or credible comparable randomized arms. Unrestricted equivalence is reported separately.
New empirical search prioritizes actual intervention and independent mediator/outcome channels in previously uninspected public protocols and repositories. Use schema/timing checks first. Purely ordinary data may calibrate the comparison but do not establish GCT layer ontology. For any new assigned binary public comparison, first freeze the endpoint and use only the whole arm joint table; if no suitable acquisition, run the exact finite coupling and counterexample replay.
~~~
