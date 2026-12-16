/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mp.CBTM

/-!
# 空白 = `sep`（α）：`blankSym` 不要求在字母表内

用户裁决（2026-12-15）：
- 受限 CBTM（DTM 参数 / |0 层）的输入是 **bool×bool 串**（`0/1/sep/#`）；
- `sep` 的纸带像 = `α`（`Im = 1`）；**引擎**：读到 `sep` 后在机器内转换成 `alpha`，
  读 `alpha` 即分支（`h_branch_rule`：`card = 2`）；
- **`blankSym` 不要求 ∈ 字母表**：ATM 层的 blank = `sep` = `α ∉ {zero, one}`。

因此 `CBTM` / `CBTM.IsRestricted` 不再含 `h_blank_in_alphabet` 字段（旧结构里它是
`blankSym ∈ alphabet`）。本文件给出一个**具体例子**：blank = `α` 的受限 CBTM，
并且其空白符号 **不在**读字母表 `{zero, one}` 内。

`ProjectionP` 的机器级同构（CBTM0 ↔ DTM）现在显式带前提 `hblank : blankSym ∈ alphabet`
（blank = `zero` 的经典投影）；blank = `sep` 的一般 ATM 情形不在该同构内：|0 机器读空白即读
字母表外符号（无转移），而 DTM 读空白仍有转移。故 P/NP 引擎不靠"读空白"，而靠
"读 `sep` ⇒ 转 `α` ⇒ 分支"。
-/

namespace Mp

/-- 常数转移结果（停住）。 -/
def haltRes : CBTMTransResult := { nextState := 0, writeSym := F4.zero, moveDir := Dir.S }

/-- 具体例：blank = sep = α 的受限 CBTM；读字母表 = `{zero, one}`；转移恒定（读数据即停）。 -/
def blankSepMachine : CBTM where
  states := {0, 1}
  startState := 0
  acceptStates := {1}
  rejectStates := {0}
  alphabet := {F4.zero, F4.one}
  transition := fun p =>
    if p.2.1 = F4.zero ∨ p.2.1 = F4.one then
      ({haltRes} : Finset CBTMTransResult)
    else ∅
  blankSym := F4.alpha
  h_start_in_states := by simp
  h_accept_subset := by
    intro q hq
    simp at hq ⊢
    omega
  h_reject_subset := by
    intro q hq
    simp at hq ⊢
    omega
  h_accept_reject_disjoint := by decide
  h_branch_rule := by
    intro q s i hs
    have hcases : s = F4.zero ∨ s = F4.one := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hs
    rcases hcases with rfl | rfl
    · change (if F4.zero = F4.zero ∨ F4.zero = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅).card = 1
      simp [F4.zero, F4.one]
    · change (if F4.one = F4.zero ∨ F4.one = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅).card = 1
      simp [F4.zero, F4.one]
  h_projection_constraint := by
    intro q s i hs him
    have hcases : s = F4.zero ∨ s = F4.one := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hs
    rcases hcases with rfl | rfl
    · change (if F4.zero = F4.zero ∨ F4.zero = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅).card = 1 ∧
        ∀ r ∈ (if F4.zero = F4.zero ∨ F4.zero = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅), F4.im r.writeSym = false
      simp [haltRes]
    · change (if F4.one = F4.zero ∨ F4.one = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅).card = 1 ∧
        ∀ r ∈ (if F4.one = F4.zero ∨ F4.one = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅), F4.im r.writeSym = false
      simp [haltRes]
  isValid := by
    intro q s i hs r hr
    have hcases : s = F4.zero ∨ s = F4.one := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hs
    rcases hcases with rfl | rfl
    · change r ∈ (if F4.zero = F4.zero ∨ F4.zero = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅) at hr
      simp at hr
      subst hr
      simp [haltRes]
    · change r ∈ (if F4.one = F4.zero ∨ F4.one = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅) at hr
      simp at hr
      subst hr
      simp [haltRes]
  h_transition_outside := by
    intro q s i hs
    have h0 : s ≠ F4.zero := fun h => hs (by simp [h])
    have h1 : s ≠ F4.one := fun h => hs (by simp [h])
    rcases s with ⟨a, b⟩
    cases a <;> cases b <;> simp [F4.zero, F4.one] at h0 h1 ⊢

/-- 该机器受限（κ=0 层：读字母表 ⊆ {zero,one}、转移单值）。 -/
theorem blankSepMachine_restricted : CBTM.IsRestricted blankSepMachine := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact hs
  · intro s hs
    have h' : s ∈ ({F4.zero, F4.one} : Finset F4) := hs
    have hcases : s = F4.zero ∨ s = F4.one := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using h'
    rcases hcases with rfl | rfl <;> simp [F4.im, F4.zero, F4.one]
  · intro q s i hs
    have h' : s ∈ ({F4.zero, F4.one} : Finset F4) := hs
    have hcases : s = F4.zero ∨ s = F4.one := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using h'
    rcases hcases with rfl | rfl
    · change (if F4.zero = F4.zero ∨ F4.zero = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅).card = 1
      simp [F4.zero, F4.one]
    · change (if F4.one = F4.zero ∨ F4.one = F4.one then
          ({haltRes} : Finset CBTMTransResult) else ∅).card = 1
      simp [F4.zero, F4.one]

/-- 空白 = `sep` = `α`。 -/
theorem blankSepMachine_blank : blankSepMachine.blankSym = F4.alpha := rfl

/-- 空白**不在**读字母表内（`α ∉ {zero, one}`）——这正是用户更正的要点。 -/
theorem blankSepMachine_blank_not_mem :
    blankSepMachine.blankSym ∉ blankSepMachine.alphabet := by
  show F4.alpha ∉ ({F4.zero, F4.one} : Finset F4)
  decide

/-- 存在性汇总：存在受限 CBTM，其 blank = `sep` = `α` 且 blank ∉ 读字母表。 -/
theorem exists_restricted_blank_sep :
    ∃ M : CBTM, CBTM.IsRestricted M ∧ M.blankSym = F4.alpha ∧ M.blankSym ∉ M.alphabet :=
  ⟨blankSepMachine, blankSepMachine_restricted, blankSepMachine_blank,
    blankSepMachine_blank_not_mem⟩

/-- 读空白（`α`）无转移（读字母表外符号 ⇒ 转移 = ∅；受限机在空白处停住）。 -/
theorem blankSepMachine_transition_blank (q : ℕ) (i : ℤ) :
    blankSepMachine.transition (q, blankSepMachine.blankSym, i) = ∅ :=
  blankSepMachine.h_transition_outside q blankSepMachine.blankSym i
    blankSepMachine_blank_not_mem

end Mp
