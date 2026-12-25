module

public import GIMachine.Perm.Apply

@[expose] public section

/-!
# Preparing the operands of a binary permutation operation

The input is the concatenation of two self-delimiting tables. The machine
looks at the size of the first table, keeps a copy in register 8 and places
the second table in register 0. Registers 2 and 7 hold the size.
-/

namespace GI.RAM

def preparePair : Program :=
  .seq (copy 0 8 4)
    (.seq (readUnary 0 2)
      (.seq (copy 2 7 4) (.seq (copy 2 3 4) (skipFields 0 3))))

variable {n : Nat} (σ τ : Equiv.Perm (Fin n))

def operands : Bits := (Codec.permutation n).put σ ++ (Codec.permutation n).put τ

def prepared : State :=
  (((State.initial ((Codec.permutation n).put τ)).set 8 (operands σ τ)).set 2 (ones n)).set 7 (ones n)

def prepareCost : Nat :=
  13 * (operands σ τ).length + 2 * (entries σ).length + 34 * n + 17

theorem entries_fields :
    entries σ = fields ((List.ofFn (⇑σ)).map fun x => x.val + 1) := by
  unfold entries fields
  rw [List.flatMap_map]
  rfl

theorem preparePair_exec :
    Executes preparePair (State.initial (operands σ τ)) (prepared σ τ) (prepareCost σ τ) := by
  let s := State.initial (operands σ τ)
  let values := (List.ofFn (⇑σ)).map fun x => x.val + 1
  have hl : values.length = n := by simp [values]
  have h₀ : s.reg 0 = operands σ τ := rfl
  have h₈ : s.reg 8 = [] := rfl
  have h₂ : s.reg 2 = [] := rfl
  have h₇ : s.reg 7 = [] := rfl
  have h₃ : s.reg 3 = [] := rfl
  have h₄ : s.reg 4 = [] := rfl
  have h₁ := copy_exec s (i := 0) (j := 8) (k := 4) (by decide) (by decide) (by decide) h₄
  rw [h₈, h₀, List.append_nil] at h₁
  let t := s.set 8 (operands σ τ)
  let second := (Codec.permutation n).put τ
  have hread := readUnary_exec t (show 0 ≠ 2 by decide) n (entries σ ++ second)
    (by simp [t, h₀, operands, permutation_put, second])
  let u := (t.set 0 (entries σ ++ second)).set 2 (ones n)
  have hc := copy_exec u (i := 2) (j := 7) (k := 4) (by decide) (by decide) (by decide)
    (by simp [u, t, h₄])
  simp only [show u.reg 2 = ones n from State.set_here ..,
    show u.reg 7 = [] by simp [u, t, h₇], List.append_nil, ones_length] at hc
  let v := u.set 7 (ones n)
  have hd := copy_exec v (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)
    (by simp [v, u, t, h₄])
  simp only [show v.reg 2 = ones n by simp [v, u],
    show v.reg 3 = [] by simp [v, u, t, h₃], List.append_nil, ones_length] at hd
  have he := skipFields_exec (v.set 3 (ones n)) (show 0 ≠ 3 by decide) values second
    (by simp [v, u, entries_fields, values]) (by simp [hl])
  rw [hl, ← show entries σ = fields values from entries_fields σ] at he
  have ready : ((v.set 3 (ones n)).set 0 second).set 3 [] = prepared σ τ := by
    simp [prepared, v, u, t, second, State.initial, State.set, funext_iff, s]
    intro i
    split_ifs <;> first | rfl | omega
  rw [ready] at he
  simp only [show t.reg 2 = [] by simp [t, h₂], List.append_nil] at hread
  have h := h₁.seq (hread.seq (hc.seq (hd.seq he)))
  unfold prepareCost
  rw [show 13 * (operands σ τ).length + 2 * (entries σ).length + 34 * n + 17 =
    1 + (13 * (operands σ τ).length + 3) +
      (1 + (4 * n + 3) + (1 + (13 * n + 3) +
        (1 + (13 * n + 3) + (2 * (entries σ).length + 4 * n + 1)))) by omega]
  exact h

end GI.RAM
