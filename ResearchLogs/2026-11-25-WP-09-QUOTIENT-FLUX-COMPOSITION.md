# WP-09 联合通量商转移的复合（GCT-T071）

## 规格

从 `main` 的 `00b2a365d2f9d8a45754f51045ddde52c8020470` 接续。给定有限源状态、非负归一化转移、每条动作边的通量标签，以及两个划分，细划分细化粗划分。假定细划分已经满足联合通量相容，可以构造精确细商。第二层映射只改变状态类，通量标签取原值。

对任一细类的一步转移，按粗后继类与通量汇总，所得每个联合结果的概率等于从任意原代表直接汇总的结果。此处无需粗划分先相容。恰当属于同一粗类的各细类都给出同样的汇总行时，粗划分满足联合通量相容，可以构造只依赖粗类的第二级商核。

## 定理与见证

`reading_probability_pushforward` 证明有限分布依次映射等于沿复合映射计算每个读数概率。把细商候选对映到粗类并保留标签，得到的有限候选集合与直接构造的粗商候选集合相同。`coarsened_fine_flux_row_on_representative` 由推前复合得到所有联合结果的质量等式，包含有限集合之外的零质量。核与候选集的结论允许无限动作和无限通量标签类型，并要求商类和标签可判等。[推前公式](../GCT/Branching/ObservationLaw.lean) · [商转移复合](../GCT/Branching/QuotientFluxComposition.lean)

`flux_probability_stable_iff_coarsened_fine_rows_agree` 给出第二层相容性的等价判据。`iterated_quotient_flux_kernel_eq_direct` 证明两层均相容时，两级商核与直接粗商核相等。若初始的两种读数已经有细粗关系，各自细化到 `n−c` 的上界后，所得相容划分仍保持该关系。[相容判据与核等式](../GCT/Branching/QuotientFluxComposition.lean)

动作有限且通量有零与加法时，`expected_at_iterated_quotient_flux_stop_eq` 证明任意共同粗层公开记录、策略、停止规则、步数上限和初始累计值下，细商与两级商的终点函数期望相同。细商用粗类解码的公开读数，直接粗商与两级商使用同一核。这同时给出同一个终点联合事件的概率等式。规则若能够读取额外的细类信息，则须另行验证可读信息的匹配。[停止结果](../GCT/Branching/QuotientFluxComposition.lean)

正例复用四状态均匀重抽模型。细商保留第一个布尔位，粗商只有一类。通量为一时，两个细后继类的概率各为 `1/4`，合并为 `1/2`。在首次零通量即停、最多两步的共同规则下，从原模型和两级商得到累计通量为二的概率均为 `1/4`。[汇总与停止见证](../Examples/QuotientFluxComposition.lean)

反例沿用隐藏通量配对。细层区分每个状态，因此相容。粗层只保留第一个布尔位，两个落入同一粗类的起点对原读数和通量分别有相同边际，但汇总后的「后继读数为真、通量一」质量分别为 `1/2` 和 `0`。两个边际一致不足以给出第二级商转移。[第二级失败见证](../Examples/QuotientFluxComposition.lean)

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）与 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。临时验收声明先因复合模块缺失而编译失败，实现后同一声明通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-quotient-composition-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Branching.QuotientFluxComposition Examples.QuotientFluxComposition \
    Examples.QuotientFlux Examples.StoppedFluxProjection Examples.FluxProbabilityDecision
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 121 个 Lean 文件和 120 个模块，2,291 项项目声明通过基础依赖审计。两级与直接商核等式、停止期望等式、第二级失败反例均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 61 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 尚未核实。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

独立复核在临时目录重建了推前、精确商核、复合核及两组见证的字节一致副本。专项依赖审计覆盖 316 项项目声明。复核核对了有限候选集合的像、所有联合结果的概率，以及保持粗层可读信息时的有界重放范围。

历史原包仍缺。源提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-09-QUOTIENT-FLUX-COMPOSITION.md` 定位。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-09，研究同时粗化状态和通量标签时，怎样的标签映射可保留沿途通量累加及停止联合结果。
