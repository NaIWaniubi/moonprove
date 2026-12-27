# Changelog

## 0.2.1 — 2026-12-27 (初审复审整改：MoonBit 负数除法语义)

- **修复错误证明**：`/`、`%` 改为 MoonBit 的向零截断语义（`-1 / 2 == 0`，
  `-1 % 2 == -1`），不再使用 Euclidean/floor 除法；`assert -1 / 2 < 0` 现在
  报告 violated 而不是 proven。
- `clear_division` 的线性化重写按被除数符号分正负两支（负支使用 `ceil`
  等价式）并通过既有析取拆分处理；`DivLit`/`ModLit` 的区间上界同步改为
  截断语义，负被除数的余数范围覆盖 `-(k-1)..k-1`。
- 新增 1 个求解器暴力对拍测试和 4 个端到端回归测试，测试总数 71；全部
  10 个语料样例判决保持不变（中点边界 `examples/02` 仍可证）。
- 发布到 mooncakes.io：`NaIWaniubi/moonprove@0.2.1`。

## Unreleased — 2026-12-17 (初审驳回整改：三态验证可靠性)

- **循环归纳修复**：保持义务现在先把循环体赋值的变量 havoc 为任意符号，再在循环体
  结束后的 store 重新求值 invariant 并检查；退出状态同样 havoc 并重新求值
  invariant ∧ ¬cond；只有入口与保持义务都证明时才假设 invariant，否则标记路径
  taint，把可满足的反例查询降级为 `unknown`。多个 invariant 的违反条件修正为
  `¬(I1 ∧ I2)`，`require` 现在进入函数体入口假设。
- **不再静默跳过不支持的表达式**：`eval_expr` 返回 `Value(Term)` 或
  `Unsupported(reason)`；不支持的 `assert`/`require`/`ensure` 生成 `unknown`
  义务，不支持的 `let`/赋值绑定 tainted 值，不支持的 `if` 条件探索两分支并 taint，
  不支持的循环 invariant/条件报告 `unknown` 并 havoc。
- **求解器修复**：删除会错误反驳可满足查询的除法端点替换；`clear_division` 推广为对
  任意右端项的双向等价重写；`wrap` 消除改用 Int64 真实 `2^(w-1)` 阈值且要求
  `high < half`；Fourier–Motzkin `normalize` 仅在常数也能整除 gcd 时约分；
  边界探测先校验变量范围并增加双变量候选组合；顶层析取支持带深度上限的 case-split。
- **测试**：新增 160 个确定性随机 4-bit 查询的穷举差分对拍与 12 个端到端回归；
  测试总数 66；`examples/02`、`examples/03` 所有断言可证，`examples/04` 更新为
  `x + y + 2` 在域顶端的真实回绕反例。CLI 文本反例使用变量名（如 `x = -1073741824`）。

## 0.2.0 — 2026-11-10

- **SARIF 2.1.0 output** (`--format sarif`, or `--json` for the plain shape). A
  verifier a CI cannot read is a verifier nobody runs twice: `violated` maps to
  `error`, `undecided` to `warning`, and proven obligations are emitted at `none`
  so a reviewer sees what was checked, not only what failed. Counterexamples are
  rendered with the variable's own name (`x = -1073741824`, not `v1 = ...`).
- `--format` rejects an unknown value with exit 2 instead of falling back to text.
- Seven tests pin the SARIF shape (version, driver, rule ids, level per verdict,
  location line, named counterexample, escaping); the CLI smoke parses a real
  document and checks the same fields.
- Removed the empty `src/rules` directory left over from the skeleton.

## 0.1.1 — 2026-11-10

- Dropped `moonbitlang/parser` from the module's dependencies. The surface
  language has its own lexer and parser by design — it is a subset with contracts
  added, and a general parser would accept far more than the verifier can reason
  about — so nothing imported the dependency. Declaring one it never uses is what
  a licence review flags first.
- `README.md` gained a section mapping the project onto the hackathon's six
  acceptance criteria, including where it falls short of the suggested 10,000
  effective lines and why.

No behaviour change; all 47 tests, the corpus check and the CLI smoke still pass.

## 0.1.0 — 2026-11-09

First release. A bounded verifier for MoonBit-style code: every contract and
assertion gets one of three verdicts — proven, violated with a counterexample, or
undecided with a reason.

- `src/solver`: a sort-aware simplifier, interval refutation, Fourier–Motzkin
  elimination and boundary search. `Unsat` only ever comes from the first three;
  `Sat` only ever from a checked model.
- `src/symir`: lexer and recursive-descent parser for the surface language, with
  the full precedence cascade and contract syntax.
- `src/explore`: path-sensitive symbolic execution; loops verified by induction
  rather than unrolled, so an unbounded loop can be proven.
- `src/verify`: the driver both entry points share.
- `cmd/main`: `verify`, `explain`, `dump`, with exit codes 0/1/2/3.
- `src/web` + `web/index.html`: a single-file playground running the same MoonBit
  compiled to wasm.
