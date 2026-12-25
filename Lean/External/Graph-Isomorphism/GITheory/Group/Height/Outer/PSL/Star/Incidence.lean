module

public import GITheory.Group.Height.Outer.PSL.Star.Product

@[expose] public section

/-!
# Opposite and mixed incidences

Commutation forbids simultaneous vanishing for a column root and a row
root. The test against the conjugate determines whether their indices
are equal. These two tests survive an arbitrary automorphism.
-/

namespace GI.Height.OuterBudget.Star

open Matrix GI.LinearRoot Projective
open scoped MatrixGroups

variable {F : Type*} [Field F] [Finite F] {n : ℕ} {i j : Fin (n+2)}
    {r s : Ray F (Fin (n+3) → F)} {a b : Fˣ} {e : MulAut PSL(n+3,F)}

omit [Finite F] in
theorem transfers (x y : PSL(n+3,F)) :
    Commute (e x) (e y) ↔ Commute x y := by
  constructor
  · intro h
    show x*y = y*x
    apply e.injective
    rw [map_mul,map_mul,h.eq]
  exact fun h => h.map e

theorem not_both (hr : r.Rep (e (root (Fin.succ_ne_zero i) (a : F))))
    (hs : s.Rep (e (root (Fin.succ_ne_zero j).symm (b : F)))) :
    ¬ (r.f s.v = 0 ∧ s.f r.v = 0) := by
  rw [← hr.commute hs,transfers,(coordinateRay_rep _ a).commute (coordinateRay_rep _ b)]
  simp [coordinateRay,b.ne_zero]

theorem either (hr : r.Rep (e (root (Fin.succ_ne_zero i) (a : F))))
    (hs : s.Rep (e (root (Fin.succ_ne_zero j).symm (b : F)))) :
    r.f s.v = 0 ∨ s.f r.v = 0 ↔ i ≠ j := by
  rw [← hr.conjugate_commute hs,← map_inv,← map_mul,← map_mul,transfers,
    (coordinateRay_rep _ a).conjugate_commute (coordinateRay_rep _ b)]
  by_cases hij : i = j
  · subst j
    simp [coordinateRay,a.ne_zero,b.ne_zero]
  simp [coordinateRay,hij,Ne.symm hij]

theorem configuration (e : MulAut PSL(n+3,F))
    (X Y : Fin (n+2) × Fˣ → Ray F (Fin (n+3) → F))
    (hX : ∀ i, (X i).Rep (e (root (Fin.succ_ne_zero i.1) (i.2 : F))))
    (hY : ∀ i, (Y i).Rep (e (root (Fin.succ_ne_zero i.1).symm (i.2 : F)))) :
    Configuration X Y where
  xx i j := by
    apply (hX i).pencil (hX j) ((root_comm _ _ _ _).map e)
    rw [← map_mul]
    exact small_product e _ _ (column_product _ _ _ _)
  yy i j := by
    apply (hY i).pencil (hY j) ((root_row _ _ _ _).map e)
    rw [← map_mul]
    exact small_product e _ _ (row_product _ _ _ _)
  opposite i j h := by
    have hn := mt (either (hX i) (hY j)).mp (not_not.mpr h)
    exact not_or.mp hn
  cross i j h := by
    have hn := not_both (hX i) (hY j)
    rcases (either (hX i) (hY j)).mpr h with hv|hf
    · exact Or.inr ⟨hv,fun h0 => hn ⟨hv,h0⟩⟩
    exact Or.inl ⟨fun h0 => hn ⟨h0,hf⟩,hf⟩

end GI.Height.OuterBudget.Star
