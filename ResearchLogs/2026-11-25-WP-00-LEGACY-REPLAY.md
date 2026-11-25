# WP-00 历史证明隔离复验

用户提供的 `Universe_Universal_Input_Time_Verification.zip` 恢复了 LEG-03、LEG-02 和 LEG-01。三层 ZIP 的字节摘要、成员 CRC 和路径通过核对。以当前 `main` 提交 `010535e85e01809a221f10fb43f822c59dedf6c1` 的锁定依赖为基础，按 LEG-01、LEG-02、LEG-03 的顺序重新编译原始证明源码。[原包摘要和目录](../docs/LEGACY_IMPORT.md) · [恢复取证](2026-11-25-WP-00-ARCHIVE-RECOVERY.md)

## 复现范围

在仓库根目录使用 Lean `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`），准备当前锁的依赖编译产物后运行以下命令。[复现脚本及独立见证](../scripts/replay_legacy.py)

```bash
python3 scripts/replay_legacy.py /path/to/Universe_Universal_Input_Time_Verification.zip
```

脚本只读取摘要已匹配的 ZIP，逐包在空临时目录中重新生成证明模块的 `.olean`。使用工作区已有的 Lean 和依赖编译产物，核对全部九个依赖包的锁定提交及已跟踪源码。LEG-01 和 LEG-02 使用锁定的 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`，LEG-03 的证明模块在无 Mathlib 搜索路径下编译。包内报告用于比对历史记录，包内安装、验证脚本与 Lake 配置均未执行。

新审计从合并后的内核环境按模块归属枚举安全声明，覆盖 Lean 生成的辅助定理和私有定义。允许的逻辑依赖为 `propext`、`Classical.choice`、`Quot.sound`。逐个比对历史索引中每条定理的名字与完整依赖集合。Lean `4.19.0` 的代码生成器会登记运行时条目，包括标记为 `unsafe` 的编译缓存。审计按内核标识另行计数，并检查全部安全声明的传递依赖。首次生成的审计对这些缓存也收集了依赖，在修正范围后重新编译全包。证明源码的禁词检查通过。[固定 Lean 版本的编译缓存实现](https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/src/library/compiler/util.cpp#L561-L574) · [特化器的运行时声明](https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/src/library/compiler/specialize.cpp#L958-L974)

| 原包 | 编译模块 | 安全内核声明 | 其中定理 | 历史索引逐项匹配 | 其中无基础依赖 | `unsafe` 编译声明 / 仅代码生成器名称 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| LEG-01 | 15 | 482 | 305 | 255 | 111 | 256 / 122 |
| LEG-02 | 3 | 52 | 30 | 30 | 16 | 59 / 30 |
| LEG-03 | 4 | 64 | 31 | 29 | 21 | 31 / 13 |
| 合计 | 22 | 598 | 366 | 314 | 148 | 346 / 165 |

## 新编译的代表性实例

| 原包 | 正例 | 去掉关键条件后的边界 |
| --- | --- | --- |
| LEG-01 | 在 `Bool × Bool` 上，取第一位的否定可唯一经第一位的可达像分解。两个不同的合法世界支持单实际和多实际两种指派，且二者都与同一给定观察世界相容。 | `(false,false)` 和 `(false,true)` 的第一位相同，第二位不同，第二位因此无法经第一位分解。覆盖写入操作可使原先不同的状态合流。 |
| LEG-02 | 状态复制命令。恒假策略和从第 2 步起返回真的策略对任何共同初态产生相同的前两步状态。 | 若把一致期限扩至时刻 3，策略在第 2 步已不一致，时刻 3 的状态可以分开。 |
| LEG-03 | `Nat × Bool → Nat` 的第一投影重复每个位置。它保留钟读数与布尔观测的联合出现关系，以及关于二者的逐点规律。 | 常值 `Unit → Bool` 只访问 `false`。原有联合读数 `(true,false)` 因此消失。 |

## 历史命题与当前框架

| 历史条目 | 可追溯声明 | 对应范围与剩余价值 |
| --- | --- | --- |
| T001 | LEG-03 `Time/UniversalInput.lean` 的 `joint_factors_through_any_shared_reachable_input`、`not_every_output_combination_is_attainable` 与 `update_descends_iff_joint_fibers_are_preserved` | 联合读出和降级对应 T045。闭合更新对应层级动力学的纤维保持条件。各分量分别可达时，组合仍可能不可达。 |
| T002 | LEG-03 `Time/RelationalClock.lean` 的 `target_decoder_exists_iff_clock_fibers_are_consistent`；`Time/Reparametrization.lean` 的 `correlation_reparam_iff_of_surjective`、`relational_law_iff_after_surjective_reparam` 和 `causal_order_survives_direction_preserving_reparam` | T012 覆盖读数纤维上的目标解码，T081–T083 给出自然数钟构造及其条件。重参数化的联合出现和方向定理可接入 WP-04。整数取负是反转方向的双射。 |
| T003 | LEG-02 `Extensions/EntropyOrder.lean` 的 `fiberCard_le_of_factor`、`fiberCard_lt_iff_distinct_high_witness`、`reversible_time_can_raise_then_lower_ambiguity` | T018 对应有限纤维计数。可逆状态变化可以使观察歧义先增后减；计数对象是辨识歧义，热力学熵需要独立模型。 |
| T004 | LEG-01 `Generalized/Factorization.lean` 的 `factorsThrough_iff_fiberRefinement`、`reversible_family_has_no_loss`；`Generalized/LocalLayers.lean` 的 `local_recovery_and_no_global_recovery` | 已实现读数的降级见 T019、T045。若每层可恢复同一完整源态，则各层的可达像可逆对应。单层编码可逆与上游已丢失的信息可同时成立。 |
| T005 | LEG-01 `Generalized/Branching.lean` 的前缀因果性；LEG-02 `Extensions/Feedback.lean` 的 `scheduled_run_agrees_through_horizon`、`same_closed_trajectories_different_interface_response` | 后一声明把边界延伸到任意初态、全部离散时刻。闭环更新即使产生完全相同的轨迹，干预把命令设到闭环规则从未产生的状态–命令组合时，响应仍可能不同。当前模型已有钳制接口上的同类机制。 |
| T006 | LEG-01 `Generalized/Actuality.lean` 的 `same_law_supports_one_and_many_actuality_models`；`Generalized/Branching.lean` 的 `current_states_merge_but_histories_differ`、`noMerging_preserves_state_difference` | 当前 T021、T023、T040 分别给出不变量继承、投影合流与记录恢复的一般条件。历史实际性模型允许不同指派；其给定读出不依赖该指派。 |

最值得迁移的是重参数化。对于固定的一对钟和观测，联合可达像完全覆盖是保存所有成对读数的精确条件。旧包中对参数的满射要求是便于使用的充分条件，因果方向还需单独验证。这个接续可用重复参数、遗漏读数和次序反转三种模型检验。历史反馈结果则适合作为闭环可辨识性的回归用例。[当前时间模型](../docs/EMERGENT_TIME.md) · [钳制干预实例](../Examples/CouplingIntervention.lean) · [当前定理登记](../THEOREM_REGISTER.md)

本轮证据限于原证明模块、历史声明的依赖复核和上述代表性见证。现框架仍单独登记 88 项已验收主命题。原包中的现实应用假设需要可区分的预测和独立观测才能评估。[基础报告](../docs/FOUNDATION_REPORT.md)
