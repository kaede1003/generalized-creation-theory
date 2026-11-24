# WP-04 分支局部钟的拼合（GCT-T025）

## 规格与验收

本地与远端 work 起点为 `9ace103a22a68768a6e3c24de7fcfa2a51647397`，main 为 `31f385cb93830fb4e8058c5d1afc00475d2aefa7`。LEG-01 仍缺，基线构建和 280 项声明审计通过。

对每个分支 b 给出出现位置类型 E(b)，用依赖和类型把位置放入同一域。每个位置关联一个模型状态，并有共同值域中的局部时钟读数。主命题：在所出现的状态上存在唯一全局读数函数，且保持每条分支的局部读数，当且仅当任意两个位置只要关联同一状态，就具有相同局部读数。用 WP-04 的读数纤维判据，把状态映射当作读出，把局部时钟当作待恢复目标。这里的全局域由实际出现的位置确定，未覆盖状态的读数未约定。这条拼合判据对所给定的读数成立，未引入重标定或自动构造保序时间。

有限图取同起点 0、同终点 2 的两条路径 [0,2] 与 [0,1,2]，用 Fin 2 和 Fin 3 表示位置。局部钟取位置索引，严格递增且逐边加一，两分支在共同起点对齐，却在合流状态分别读 1 和 2。故没有保留两套单位计数的全局钟。若改用状态标签作为局部读数，两条分支仍严格递增且可拼合，较短边跨越两个单位。

先写有限反例与重新标定的正例，验证缺少接口时失败，再实现主命题。完整构建、依赖审计与独立审查通过后登记、提交并推送。

## 边界与执行证据

冲突例的起点对齐仍不足以消除合流点冲突。若仅为每条分支增加一个常数偏移，共同起点迫使这两个偏移相等，终点的一单位差异仍在。若允许更换短路径读数为 0、2，可得到严格递增但非统一步幅的计时。两条局部钟使用共同值域，且仅保证覆盖状态的唯一全局读数。约束外的边和未覆盖状态仍需要独立验证。区分按状态计时与按出现位置计时也很重要，合流不抹去历史位置。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先写实例，首次目标构建因缺少模块失败，实现后通过。短分支的标定采用位置乘二，严格递增性由自然数乘法的保序性验证。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.BranchClocks
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lake-manifest.json
  git diff --check
)
```

规范检查覆盖 34 个文件、33 个模块，完整构建和 299 项声明的依赖审计通过。主命题依赖 `Classical.choice` 与 `Quot.sound`，单位步长冲突依赖 `propext`。本模型的依赖样例与有限位置见证为 `noncomputable`，供内核化简。锁文件和空白检查通过，远端 CI 待核。

独立数学和 Lean 审稿核对共有起点、合流冲突、重标定后严格递增及实际覆盖域的量词。两位代理只读，Codex 完成实现、验证和集成。本轮未因额度中断。结束提交由 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-04-BRANCH-CLOCK.md` 定位。

若 LEG-01 仍缺，下一轮接续 WP-05 的有限概率子问题，区分概率权重下的条件不确定性和纤维基数。
