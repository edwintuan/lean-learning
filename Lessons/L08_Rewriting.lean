/-
L08 · 等式：`rfl` 的边界，`rw` 和 `simp`

为什么学这个：
L07 的 tactic 处理的是逻辑连接词（→ ∧ ∨）。数学里更常见的是等式。
`rfl` 只能证「两边算出来相同」的等式，一旦式子里有变量，多数时候就算不动了。
这时要做的是你做代数题时一直在做的事：拿一个已知的等式，把式子里的一边换成另一边。
这一步在 Lean 里叫 rewrite，tactic 是 `rw`。

检查：`lake env lean Lessons/L08_Rewriting.lean`
-/

-- ## 1. `rfl` 的边界

example (n : Nat) : n + 0 = n := rfl      -- 通过

-- 去掉下面这行开头的 `--`，读一读报错，再注释回去：
-- example (n : Nat) : 0 + n = n := rfl
--
-- 为什么一个行一个不行：`Nat` 的加法是对「第二个」参数递归定义的（类似你的 `power`）。
-- `n + 0` 的第二个参数是 `0`，直接命中第一个分支，算得出 `n`。
-- `0 + n` 的第二个参数是变量 `n`，Lean 不知道它是 `0` 还是 `k + 1`，算不下去。
-- `0 + n = n` 当然是对的，但它需要证明，不能只靠计算。

-- ## 2. 标准库里已经证好的等式
-- 一条定理就是一个可以拿来用的等式。命名规则：类型.运算_性质。

#check Nat.zero_add      -- Nat.zero_add (n : Nat) : 0 + n = n
#check Nat.add_zero      -- Nat.add_zero (n : Nat) : n + 0 = n
#check Nat.add_comm      -- Nat.add_comm (n m : Nat) : n + m = m + n

-- ## 3. `rw [等式]`：在目标里找到等式的左边，换成右边

example (n : Nat) : 0 + n = n := by
  rw [Nat.zero_add]      -- 目标从 `0 + n = n` 变成 `n = n`，`rw` 会自动用 `rfl` 收尾

-- 手里的假设也是等式，一样能用：
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1]                -- 把 a 换成 b，目标变成 `⊢ b = c`
  rw [h2]                -- 把 b 换成 c，目标变成 `⊢ c = c`，自动收尾

-- `←` 表示反方向：找等式的右边，换成左边。输入 `\l`。
example (a b : Nat) (h : a = b) : b + 1 = a + 1 := by
  rw [← h]               -- 把 b 换成 a

-- 多个等式可以写在一个方括号里，从左到右依次执行：`rw [h1, h2]`

-- ## 4. `simp`：自动找等式来化简
-- 标准库里有一批标了 `@[simp]` 的定理，方向都是「把复杂的换成简单的」。
-- `simp` 反复用它们改写目标，直到改不动。

example (n : Nat) : 0 + n + 0 = n := by
  simp                   -- 自动用了 Nat.zero_add 和 Nat.add_zero

-- `simp [h]` 可以把你指定的等式也加进去。
-- `simp` 不是万能的，见思考题。

/-
## 练习

把三个 `sorry` 换成证明。目标：没有 error，没有 `sorry` 的 warning。

规则：这三题只许用 `rw`，不许用 `simp`。需要的库定理都在第 2 节里。
每写一步就看 infoview 里目标变成了什么。

思考题（把回答写成注释）：
三题都做完后，把 (b) 的证明临时换成 `by simp`，看报错里剩下的目标是什么。
`simp` 化简掉了哪一部分？没处理哪一部分？
猜一下为什么 `Nat.add_comm` 没有被标成 `@[simp]`。
（提示：如果 `simp` 用它，改写会在什么时候停下来？）
-/

-- (a)
theorem my_add_right (a b c : Nat) (h : a = b) : a + c = b + c := by
  sorry

-- (b)
theorem my_swap (a b : Nat) : a + b + 0 = b + a := by
  sorry

-- (c)
theorem my_chain (a b c : Nat) (h1 : a = b + c) (h2 : c = 0) : a = b := by
  sorry
