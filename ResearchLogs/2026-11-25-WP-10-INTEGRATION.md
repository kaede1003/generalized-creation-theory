# WP-10 共享有限模型的联合验证（GCT-T024）

## 规格与验收

本地和远端 work 起点为 `316b5f1c2cf79ca72f3537844acd21cdfe8821b0`，main 为 `31f385cb93830fb4e8058c5d1afc00475d2aefa7`。LEG-01 仍缺，基线构建和 269 项声明审计通过。

全域为八个布尔三元组 (x,m,t)，变量分别表示可见位、记忆位、标签。布尔控制 u 唯一指定更新 (x,m,t)→(m,u,t)。低层读出 x，联合读出 (x,w(x)+w(m))，w 为布尔权重 0 或 1。要求以下结论在同一模型内成立。

- 联合读数 (b,n) 实际可达当且仅当 n=w(b) 或 n=w(b)+1。以 m=false/true 构造两个见证。请求 (true,0) 冲突，两个分量都能各自达到。
- 联合读数相等可以通过自然数加法消去 w(x)，再由 w 的单射性恢复 m。故同控制下仍同联合读数，WP-06 的既有定理给出已实现读数上的唯一更新。
- 初态 (false,false,false) 下，控制词 [false] 与 [true] 当前同低层读数。加同一个 false 使低层分歧，再加同一个 false 使完整状态合流。
- t 在每个动作下保持，由 WP-07 延伸到有限词。两个不同标签、其余两位相同的源态在所有共同延续下同联合读数，但始终具有不同标签。它们是不同起点，同源分支不能产生不同守恒标签。

先写有限见证和反例，检查缺少模型时编译失败，再实现模型及所需等式。复用已验证的投影、守恒及分支定理，完成完整构建、依赖审计和独立审查。该有限模型是相容性见证，不要求现实系统用这些状态或单位。

## 边界与执行证据

联合像按所有合法源态表述。另一个匿名 Lean 检查显示，从给定原点输入任意两个布尔控制，恰写入可见位及记忆位并保留原标签。因此这里联合像也能从该原点两步达到。源态的另一标签仍不能从这个原点达到。联合读出可恢复记忆位，单步低层粗读出则会先遮蔽控制差异。按照同一后缀比较、当前状态合流和两条历史相同是三个不同命题。

Lean `4.19.0`（`6caaee842e94`），Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。先写实例，目标构建因模型与联合读出尚未定义失败。加入模型后显式标注联合读出的投影类型，使同余证明按 Bool×Nat 推断，随后通过。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build Examples.Integrated
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lake-manifest.json
  git diff --check
)
```

规范检查覆盖 32 个文件和 31 个模块，完整构建和 280 项声明的依赖审计通过。联合可达、延迟分歧后合流和标签守恒定理的基础依赖为空。联合更新相容与标签不可见两个定理只依赖 `propext`。模型、联合读出和初值的 `noncomputable` 定义用于内核化简。锁文件和空白检查通过，远端 CI 待核。

独立数学与 Lean 审稿复核了联合像、同读数的动作相容、延迟次序及不同起点的标签反例。两位代理只读，Codex 完成实现、集成与验证。本轮未因额度中断。结束提交由 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-10-INTEGRATION.md` 定位。

若 LEG-01 仍缺，下一轮可接续 WP-04 的分支钟兼容性，检验局部读数在合流或重叠状态上何时能拼合。
