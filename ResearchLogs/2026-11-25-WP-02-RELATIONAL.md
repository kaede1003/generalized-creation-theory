# WP-02 关系式生成的有限复合（GCT-T033）

## 规格与验收

本地和远端 main 起点为 `7b5b22b03774c9fca9d8a704fdab05d04a446998`。LEG-01 仍缺，基线全量构建与 484 项声明审计通过。

给定状态类型 S，以及 `step : Action → S → S → Prop`，一个动作和旧状态可对应零个、一个或多个后继。空词的可达关系是状态相等。非空词可达的定义是存在某个首步后继，尾词从该后继能到达目标。若 S 是合法源态子类型，则所有状态量词相应限定于合法域。

主命题：从 s 执行 `first ++ second` 可达 t，当且仅当存在某个中间状态 m，使前段从 s 到 m 且后段从 m 到 t。归纳前段长度，非空时用尾段归纳假设把同一个中间态传过存在量词。把确定性偏作用翻译成 `step(a,s)=some t` 的图关系，关系可达与原偏作用的成功结果等价。

有限模型用 Bool 表示状态。标签 false 从状态 false 可到任一布尔状态。标签 true 仅从 true 到 true。组合词在起点 false 只有终点 true，但选择第一步的 false 后继会失败。复合保留存在可继续的分支。终点关系不计算不同路径的数目，也没有随机权重或必然成功的含义。

先写有限分支与阻塞例子，验证缺少模块时失败，再实现关系复合及偏作用图嵌入。运行完整构建、依赖审计与独立审查后登记，直接在 main 提交并推送。

## 边界与执行证据

复合中的中间态存在但未必唯一。即使整个词有唯一可达终点，仍可能有阻塞的首步后继。若要证明对所有选择均成功或对这些选择赋予概率，需要另行定义。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先写实例时目标构建因缺少模块失败，实现后通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.RelationalActions
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json
  git diff --check
)
```

规范检查覆盖 48 个文件、47 个模块。完整构建和 503 项声明审计通过。两个通用定理和具名门控反例依赖 `propext` 和 `Quot.sound`。锁文件、CI 配置和空白检查通过。远端 CI 待核。

独立数学及 Lean 审稿复核了实际中间态、偏作用图嵌入及单一终点与阻塞分支共存。两位代理只读，Codex 完成实现、验证和集成。本轮未因额度中断。结束提交可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-02-RELATIONAL.md` 定位，直接提交并推送 main。

若原包仍缺，下一轮可检验关系式降级，区分仅投影可达边与能被每个相容源态提升的边。
