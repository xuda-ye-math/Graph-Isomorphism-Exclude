module

public import GIE.Crown.Columns
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-! # No single small-section subgroup covers all rooted automorphisms -/

noncomputable section
namespace GIE.Crown

open GI Equiv
variable {q m k t r : ℕ}

theorem too_large (lo : 5 ≤ t) (h : t < r) :
    ¬GammaHat t (Perm (Fin r)) := by
  intro w
  have : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  have : IsSimpleGroup (alternatingGroup (Fin r)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  have g := GammaHat.of_injective (alternatingGroup (Fin r)).subtype
    (alternatingGroup (Fin r)).subtype_injective w
  obtain ⟨f,hf⟩ := g.simple
  have a := Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective f hf)
  rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_perm,
    Nat.card_fin,Nat.card_fin] at a
  have b : 2 * t.factorial < (t+1).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos t)
  exact (b.trans_le (Nat.factorial_le h)).not_ge a

/-- This rules out a covering group on the full vertex set. It does
not rule out smaller cores or lists of separate trials. -/
theorem obstruction (v : Fin m → Vertex q) (size : m ≤ k) (lo : 5 ≤ t) (gap : t < q-k)
    (H : Subgroup (Perm (Vertex q))) (small : GammaHat t H) :
    ∃ p, fixes v p ∧ p ∉ H := by
  by_contra! all
  obtain ⟨f,hf,e⟩ := copy v size
  let g := f.codRestrict H (fun p => all _ (e p))
  have l : Function.Injective g := fun _ _ u => hf (congrArg Subtype.val u)
  exact too_large lo gap (GammaHat.of_injective g l small)

end GIE.Crown
