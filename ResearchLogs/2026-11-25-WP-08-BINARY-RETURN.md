# WP-08 二值概率回传的分布识别（GCT-T077）

## 规格

从 `main` 的 `e3b233bdab92144c2b1e452140b4870cfd787b48` 接续。高层状态与低层读数均为布尔值。干预选择一个高层概率分布。给定高层状态后，低层读数按固定回传通道抽取，即各次干预共用相同的条件概率行。以既有的归一化分布及其混合表示这两步。

设 `p` 为高层状态取真的概率，`a`、`b` 分别为高层状态为假、真时低层读数取真的概率。目标是判断何时可以从生成的低层分布唯一恢复整个高层分布。数值恢复使用通道已标定的 `a` 和 `b`，其中概率为精确值。[有限分布与混合](../GCT/Entropy/Categorical.lean)

## 定理与见证

`binary_return_true_mass` 展开混合得 `q = a + (b−a)p`。布尔分布的另一项质量由归一化给定，所以 `q` 确定完整低层分布。`binary_return_injective_iff` 证明固定通道能由低层分布唯一确定任意高层分布，恰当 `a ≠ b`。此时 `binary_return_decode_true_mass` 从实际生成的低层真值概率 `q` 恢复 `p = (q−a)/(b−a)`。

`binary_return_true_mass_sub` 和 `binary_return_distance` 给出两个干预的有符号差及其绝对值的精确缩放。两行的真值概率差为 `b−a`，所以绝对低层差等于 `|b−a|` 乘以绝对高层差。当通道精确固定且 `a ≠ b` 时，低层概率误差经该逆式按 `1/|b−a|` 放大。[回传定理](../GCT/Causality/BinaryReturn.lean)

带噪正例的两行真值概率为 `1/4` 与 `3/4`。高层真值概率 `1/4` 和 `3/4` 产生低层真值概率 `3/8` 和 `5/8`。两种高层状态均可能返回两种低层读数，但逆式 `2(q−1/4)` 仍能恢复任意高层真值概率。概率差精确减半。[带噪见证](../Examples/BinaryReturn.lean)

固定通道若两行都返回真值概率 `1/2`，任意高层分布的整个低层分布都相同。原来概率为 `1/4` 和 `3/4` 的干预也得到同一个结果。[相同行反例](../Examples/BinaryReturnBoundary.lean)

若两次干预使用的回传通道可以不同，通道各自拥有不同行仍不足以把低层对照归因于高层。一个通道的两行为 `1/4, 3/4`，另一个的两行为 `3/4, 1/4`。分别施加高层真值概率为 `1/4` 和 `3/4` 的干预时，两个低层真值概率均为 `3/8`。将高层真值概率固定为 `1/4` 时，仅切换通道就得到 `3/8` 与 `5/8`。如果两个各自不同的通道分别独立标定且满足单射条件，仍可以分别代入各自逆式。共享通道条件约束的是直接比较低层分布。[变通道反例](../Examples/BinaryReturnBoundary.lean) · [确定性干预与路径对照](../Examples/CouplingIntervention.lean)

真值概率对应分布参数。单次随机读数只给出其中一次抽样，有限次样本仍需统计估计。实际干预是否只改变高层分布及回传是否固定，需要独立的校准和观测。

## 复现与独立复核

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。单射与逆式的验收声明先因新模块缺失而失败，实现后通过。独立复核校对了归一化、带符号的概率差、相同行及干预改变通道的反例。另对斜率为 `−1/2` 的通道核对逆式，从低层真值概率 `5/8` 恢复高层真值概率 `1/4`。核心与反例的字节一致副本通过 78 项声明的专项依赖审计。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-return-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryReturn Examples.BinaryReturn \
    Examples.BinaryReturnBoundary Examples.ProbabilisticFeedback Examples.CouplingIntervention
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

定向和全库构建通过。词面检查覆盖 140 个 Lean 文件和 139 个模块，2,729 项项目声明通过依赖审计。单射、逆式、距离缩放与边界见证仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。本地验收累计 67 项，工具链、依赖锁定、构建和 CI 配置核对通过。远端 CI 状态待确认。[远端 CI](https://github.com/kaede1003/generalized-creation-theory/actions)

在资料目录、共享目录、临时工作目录及仓库按登记名称复核，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-RETURN.md` 定位源提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若可取得历史原包，恢复 WP-00。其余情况下接续 WP-08，研究已标定的有限回传通道是否会消去非零的零和有符号扰动，以此刻画所有高层分布的可识别性。检验三行虽然两两不同，但中间行等于两端平均时的失效。
