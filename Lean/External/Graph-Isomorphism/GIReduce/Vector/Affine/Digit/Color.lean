module

public import GITheory.Table.Matching
public import GITheory.Table.ColorSwaps
public import GIReduce.Algebra.Finite.Additive

@[expose] public section

/-!
# Binary color transport in the full symmetric group

The greedy matching finds one alignment or proves impossibility.
All equal-color transpositions generate the source stabilizer.
The resulting coset is oriented for right actions.
-/

namespace GI.Vector.Affine.Digit

open GI.FiniteAlgebra.Transport GI.Tables Equiv

variable {n : ℕ} (s t : Fin n → Bool)

def edge (i j : Fin n) := decide (s i = t j)

theorem closed : Matching.Closed (edge s t) := by
  intro i j a b hia hja hjb
  simp only [edge,decide_eq_true_eq] at *
  exact hia.trans (hja.symm.trans hjb)

def color := colorSwaps (fun i => (s i).toNat)

def align : Option (GeneratorCoset (Perm (Fin n))) :=
  (Matching.walk (edge s t) (List.finRange n) 1).map (fun σ => ⟨color s,σ⁻¹⟩)

theorem align_iff (g : Perm (Fin n)) :
    g ∈ answers (align s t) ↔ ∀ i, s i = t (g⁻¹ i) := by
  rw [align]
  cases h : Matching.walk (edge s t) (List.finRange n) 1 with
  | none =>
    refine iff_of_false id fun e => ?_
    have he : Matching.Fits (edge s t) g⁻¹ := fun i => decide_eq_true (e i)
    obtain ⟨_,hf⟩ := Matching.complete _ (closed s t) (π := 1) (l := List.finRange n)
      (fun i hi => False.elim (hi (List.mem_finRange i))) he
    cases h.symm.trans hf
  | some σ =>
    have hs := Matching.sound (edge s t) h (fun i hi => False.elim (hi (List.mem_finRange i)))
    have he (i) : s i = t (σ i) := of_decide_eq_true (hs i)
    change g ∈ RightSet (listGroup (color s)) σ⁻¹ ↔ _
    rw [mem_rightSet,inv_inv,color,color_generators,color_iff]
    have hb (a b : Bool) : a.toNat = b.toNat ↔ a = b := by cases a <;> cases b <;> decide
    simp only [Perm.mul_apply,hb]
    have hl (π : Perm (Fin n)) (i) : π (π⁻¹ i) = i := π.apply_symm_apply i
    have hr (π : Perm (Fin n)) (i) : π⁻¹ (π i) = i := π.symm_apply_apply i
    constructor
    · intro e i
      have h' := e (σ⁻¹ (g⁻¹ i))
      rw [hl,hl,he (σ⁻¹ _),hl] at h'
      exact h'
    · intro e i
      rw [e (g _),hr,he i]

end GI.Vector.Affine.Digit
