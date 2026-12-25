module

public import GIModel.Lengths
public import GIMachine.Encoding.Maximum
public import GIMachine.Encoding.Skip

@[expose] public section

/-!
# A complete row scan

The row is consumed in its original order. The length is used twice,
once to skip exactly the listed entries and once to update the maximum.
-/

namespace GI.RAM.Degree

abbrev rowCode {n : Nat} (xs : List (Fin n)) := (Codec.label n).list.put xs

def labels {n : Nat} (xs : List (Fin n)) : List Nat := xs.map fun i => i.val + 1

theorem rowCode_eq {n : Nat} (xs : List (Fin n)) :
    rowCode xs = Codec.nat.put xs.length ++ fields (labels xs) := by
  unfold labels fields
  rw [List.flatMap_map]
  rfl

theorem rowCode_length {n : Nat} (xs : List (Fin n)) :
    (rowCode xs).length = xs.length + 1 + (fields (labels xs)).length := by
  rw [rowCode_eq, List.length_append, Codec.nat_length]

def row : Program :=
  .seq (readUnary 0 3) (.seq (copy 3 4 5) (.seq (skipFields 0 4) (maximum 3 1 4 5)))

structure Clean (s : State) : Prop where
  r3 : s.reg 3 = []
  r4 : s.reg 4 = []
  r5 : s.reg 5 = []

variable {n : Nat}

theorem row_exec (s : State) (xs : List (Fin n)) (tail : Bits) (a : Nat)
    (hi : s.reg 0 = rowCode xs ++ tail) (ha : s.reg 1 = ones a) (hc : Clean s) :
    RunsTo row s ((s.set 0 tail).set 1 (ones (max xs.length a))) (43 * (rowCode xs).length) := by
  rw [rowCode_eq, List.append_assoc] at hi
  have h₀ := readUnary_exec s (show 0 ≠ 3 by decide) _ _ hi
  rw [hc.r3, List.append_nil] at h₀
  let t := (s.set 0 (fields (labels xs) ++ tail)).set 3 (ones xs.length)
  have h₁ := copy_exec t (i := 3) (j := 4) (k := 5)
    (by decide) (by decide) (by decide) (by simp [t, hc.r5])
  rw [show t.reg 4 = [] by simp [t, hc.r4], show t.reg 3 = ones xs.length by simp [t],
    List.append_nil, ones_length] at h₁
  have h₂ := skipFields_exec (t.set 4 (ones xs.length)) (show 0 ≠ 4 by decide) (labels xs) tail
    (by simp [t]) (by simp [labels])
  rw [show (labels xs).length = xs.length by simp [labels]] at h₂
  let u := ((t.set 4 (ones xs.length)).set 0 tail).set 4 []
  have h₃ := maximum_exec u (i := 3) (j := 1) (k := 4) (l := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) xs.length a
    (by simp [u, t]) (by simp [u, t, ha]) (State.set_here ..) (by simp [u, t, hc.r5])
  have h := h₀.seq (h₁.seq (h₂.seq h₃))
  have e : u.set 3 [] = s.set 0 tail := by
    simp only [u, t, State.swap_set _ (show 0 ≠ 4 by decide),
      State.swap_set _ (show 3 ≠ 4 by decide), State.swap_set _ (show 0 ≠ 3 by decide),
      State.set_set, s.set_eq hc.r3, s.set_eq hc.r4]
  rw [e] at h
  exact h.within.mono (by rw [rowCode_length]; omega)

end GI.RAM.Degree
