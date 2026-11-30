/-
L07 · tactic：从目标倒着往回写证明

为什么学这个：
L06 的写法叫 term 模式：你直接把证明这个值写出来，从里往外拼。
证明一长，这样写就很难，因为你得在脑子里记住每一层还差什么类型。
tactic 模式换了个方向：Lean 把「现在还差一个什么类型的值」显示给你（叫目标，goal），
你每写一条指令，目标就变简单一点，直到没有目标为止。

tactic 不是新的逻辑。它是一个帮你生成 L06 那种表达式的工具，
最后交给内核检查的东西和手写的完全一样（见第 2 节的 `#print`）。

怎么看目标：在 VS Code 里把光标放在 `by` 后面的任意一行，右侧 infoview 显示当前目标。
这一课一定要开着 infoview 做，逐行移动光标看它怎么变。

检查：`lake env lean Lessons/L07_Tactics.lean`
-/

-- ## 1. 目标长什么样
-- 光标放在 `by` 那一行的末尾，infoview 显示：
--
--   p q : Prop        ← 横线上面：你手里有的东西（参数、假设）
--   h : p ∧ q
--   ⊢ q ∧ p           ← `⊢` 后面：还差一个这种类型的值

theorem and_swap_tac (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor          -- 目标是 `∧`，拆成两个目标：`⊢ q` 和 `⊢ p`
  · exact h.right      -- 第一个目标 `⊢ q`：`exact` 直接交出一个值
  · exact h.left       -- 第二个目标 `⊢ p`

-- ## 2. tactic 生成的就是 L06 的表达式

#print and_swap_tac
-- theorem and_swap_tac : ∀ (p q : Prop), p ∧ q → q ∧ p :=
-- fun p q h => ⟨h.right, h.left⟩

-- ## 3. 五条 tactic，和 L06 的写法一一对应
--
--   目标的形状      term 模式（L06）        tactic
--   ─────────────────────────────────────────────────────────
--   任意            直接写出值              exact e
--   p → q           fun hp => ...           intro hp
--   p ∧ q           ⟨_, _⟩                  constructor
--   p ∨ q           .inl _ / .inr _         left / right
--
--   手里的东西      term 模式（L06）        tactic
--   ─────────────────────────────────────────────────────────
--   f : a → b       f (...)                 apply f     目标从 b 变成 a
--   h : p ∨ q       match h with ...        cases h with ...

-- `intro`：目标是 `p → p`。`intro hp` 之后，`hp : p` 进了手里，目标变成 `⊢ p`。
theorem imp_self_tac (p : Prop) : p → p := by
  intro hp
  exact hp

-- `apply`：目标是 `⊢ q`，手里有 `hpq : p → q`。
-- `apply hpq` 的意思是「要得到 q，用 hpq 就行，所以只要再给它一个 p」，目标变成 `⊢ p`。
theorem mp_tac (p q : Prop) (hp : p) (hpq : p → q) : q := by
  apply hpq
  exact hp

-- `cases`：手里有 `h : p ∨ q`，分两种情况，每种情况各自有一个目标。
-- `left` / `right`：目标是 `∨`，选一边去证。
theorem or_swap_tac (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp =>          -- 这种情况下手里多了 `hp : p`，目标还是 `⊢ q ∨ p`
    right              -- 选右边，目标变成 `⊢ p`
    exact hp
  | inr hq =>
    left
    exact hq

-- ## 4. 没证完会怎样
-- 去掉下面三行开头的 `--`，读一读报错，再注释回去。
-- 报错会把剩下没解决的目标原样打印出来。
-- theorem unfinished (p q : Prop) (h : p ∧ q) : q ∧ p := by
--   constructor
--   · exact h.right

/-
## 练习

把三个 `sorry` 换成 tactic 证明。目标：没有 error，没有 `sorry` 的 warning。

规则：`exact` 后面只能跟手里已有的名字，或者 `h.left` / `h.right` 这种取字段的写法。
不许 `exact` 一整个 L06 那样的表达式，否则就是把 L06 的答案抄过来了。

(a)、(b) 是 L06 做过的定理，这次换 tactic 写。(c) 是 (b) 反过来的方向，是新的。

思考题（把回答写成注释）：
写完 (a) 后在下面加一行 `#print my_imp_trans`。
它和你在 L06 手写的那个表达式一样吗？
Same
-/

-- (a) 蕴含可以传递
theorem my_imp_trans (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr
  apply hpq
  exact hp

#print my_imp_trans
-- (b) 「且」对「或」的分配律
theorem my_and_or (p q r : Prop) (h : p ∧ (q ∨ r)) : (p ∧ q) ∨ (p ∧ r) := by
  cases h.right with
  | inl hq =>
    left
    constructor
    . exact h.left
    . exact hq
  | inr hr =>
    right
    constructor
    . exact h.left
    . exact hr


-- (c) 反过来
theorem my_or_and (p q r : Prop) (h : (p ∧ q) ∨ (p ∧ r)) : p ∧ (q ∨ r) := by
  constructor
  . cases h with
    | inl hpq =>
      exact hpq.left
    | inr hpr =>
      exact hpr.left
  . cases h with
    | inl hpq =>
      left
      exact hpq.right
    | inr hpr =>
      right
      exact hpr.right
