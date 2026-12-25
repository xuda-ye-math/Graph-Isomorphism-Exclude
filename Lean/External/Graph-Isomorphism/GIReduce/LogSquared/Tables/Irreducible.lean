module

public import GIReduce.LogSquared.Tables.Orient

@[expose] public section

/-!
# A failed linear descent has an irreducible point stabilizer

Choose a complement only in the completeness proof. The smaller side
of the decomposition determines the orientation of the searched frame.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}


open Module

theorem find_frame (τ : RightAction SL(m,F) (Fin n)) (i : Fin n)
    (U : Submodule F (Vectors F m)) (hu : Invariant (τ.stabilizer i) U)
    (hbot : U ≠ ⊥) (htop : U ≠ ⊤) : ∃ z : Frame F m, Frame.fits τ i z := by
  obtain ⟨V,h⟩ := U.exists_isCompl
  have hs := Submodule.finrank_add_eq_of_isCompl h
  have ht := Submodule.finrank_lt htop
  have hp : 0 < finrank F U := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hbot)
  have he : finrank F (Vectors F m) = m := by unfold Vectors; rw [finrank_pi,Fintype.card_fin]
  rw [he] at hs ht
  by_cases hle : finrank F U ≤ finrank F V
  · exact small_side τ i U V h hu ⟨finrank F U, hp, by omega⟩ rfl (by simp; omega)
  exact large_side τ i U V h hu ⟨finrank F V, by omega, by omega⟩ rfl (by simp; omega)

theorem Obstruction.irreducible {cap : ℕ} (o : Obstruction F n cap B r)
    (U : Submodule F (Vectors F o.dim)) (hu : Invariant (o.action.stabilizer o.point) U) :
    U = ⊥ ∨ U = ⊤ := by
  by_contra! h
  obtain ⟨z,hz⟩ := find_frame o.action o.point U hu h.1 h.2
  exact o.misses z hz

end GI.LogSquared.Star.Linear
