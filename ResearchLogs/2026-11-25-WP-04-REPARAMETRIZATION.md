# WP-04 重参数化的联合读出与方向（GCT-T101）

从 `main` 的 `677e9935c145a98997f52620a9b13e6549420bd8` 接续。LEG-03 的 `Time/Reparametrization.lean` 在 `correlation_reparam_iff_of_surjective` 与 `relational_law_iff_after_surjective_reparam` 中证明了满射的充分性，用 `parameter_bijection_need_not_preserve_direction` 给出方向反例。T101 接续这两条结论，给出固定读出的必要条件以及明确的分阶段判据。[历史基线复验](2026-11-25-WP-00-LEGACY-REPLAY.md)

## 固定读出的精确条件

令 `J(t)=(C(t),O(t))` 表示同一旧参数上的钟和观测，`r:U→T` 将新参数映到旧参数。`CoversReadout r J` 要求每个旧参数 `t` 都有一个新参数 `u`，使 `J(r(u))=J(t)`。一般定理也适用于任何固定读出 `J`。它等价于 `range (J∘r)=range J`，也等价于对每个只以一个读数为输入的谓词 `P`，`P` 在所有新读数上成立恰当它在所有旧读数上成立。必要性的证明选取谓词「该读数在新域可达」。当 `J` 可区分全部旧参数时，精确条件化为 `r` 满射。[联合覆盖及逐点规律](../GCT/Time/Reparametrization.lean)

如果重参数化分为 `r:U→T` 与 `s:V→U`，复合覆盖旧读出恰当 `r` 覆盖 `J`，并且 `s` 覆盖 `J∘r`。后一步只访问前一步实际保留的读数。独立的 Lean 复核检查了两步分别省略不同旧参数、仍保留非恒定联合读出的模型，以及新旧参数域为空时的边界。[复合判据](../GCT/Time/Reparametrization.lean)

## 方向与边界

对于给定的新旧先后关系，`PreservesEarlier` 要求每个新先后对映成旧先后对。它恰是所有在旧先后对成立的二点规律普遍传到新先后对的条件。旧先后关系反自反且任意两个不同新参数可比较时，保序映射必为单射。若新域允许不可比位置，两个不同位置可映到同一旧参数，同时保留并反映给定关系。[方向判据](../GCT/Time/Reparametrization.lean) · [严格关系实例](../Examples/ReparametrizationOrder.lean)

| 对照模型 | 核验结果 |
| --- | --- |
| `(b,c)↦(b,false)`，联合读出为 `(b,¬b)` | 映射遗漏旧位置且重复访问所选位置，二种联合读出均保留，所有逐点规律保持。 |
| `b↦(b,b)`，完整布尔方阵的读出为两个坐标 | 两个边缘值域都覆盖，联合读数 `(false,true)` 消失。只在限制域上检查时会得到「两个坐标总是相等」。 |
| 布尔取反，先后为 `false` 早于 `true` | 双射保留全部读数组合，将原定方向反转。 |
| 自然数后继，旧新都使用严格小于 | 保留并反映次序，仍遗漏初始读数。 |
| `Bool × Bool → Bool` 第一投影，按第一位定义先后 | 不同且同第一位的位置不可比。第一投影合并这些位置，保留并反映所有先后对。 |

覆盖结果刻画可达读数和逐点谓词。独立的 `Fin 3 → Bool` 对照保留两种布尔读数，`false` 在旧域出现一次，在新域出现两次。出现频次、分布、持续时长与速度需要相应的保持条件。方向的正向传递也允许新关系漏记原有先后对。独立 Lean 复核以恒等映射和空的新先后关系验证了这一边界。[覆盖模型](../Examples/Reparametrization.lean) · [方向模型](../Examples/ReparametrizationOrder.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。独立审查复核了传递方向、两步精确覆盖、空域、联合遗漏和严格比较所需前提。

全库构建通过。源码规则检查覆盖 243 个 Lean 文件及 242 个模块，3,889 项项目声明通过基础依赖审计。独立隔离构建的三项新模块共 33 项声明通过同一审计。全库审计前后五个相关 Lean 文件的摘要一致。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-reparametrization-audit.XXXXXXXX)
  lake --no-cache build GCT.Time.Reparametrization Examples.Reparametrization Examples.ReparametrizationOrder
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
