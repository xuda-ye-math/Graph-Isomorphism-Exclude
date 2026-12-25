module

public import GITheory.LogSquared.Exceptional.ReeAction

@[expose] public section

/-!
# Outer solvability for every sufficiently large simple large Ree model
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

open GI.Simple GI.Wilson

set_option exponentiation.threshold 1024 in
theorem ree_outer {T : Type} [Group T] [Finite T] (h : LargeRee.{0,0} T)
    (hl : 2^1024 < Nat.card T) : Group.IsSolvable (Outer T) := by
  obtain ⟨m,F,_,_,_,hc,K,hd,hk,p,hp,hz⟩ := h
  rcases field_cases hc with h₂ | hq
  · have hs := Wilson.order p hp
    rw [h₂] at hs
    exact (hl.not_ge (hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 676 ≤ 1024)))).elim
  have ht := iterate_twist hc
  obtain ⟨e⟩ := cover_equiv ht hq (trivial_center ht hq) hd hk p hp hz
  have := Ree.solvable ht hq
  exact Group.isSolvable_of_surjective (f := (outerCongr e).toMonoidHom)
    (outerCongr e).surjective

end GI.LogSquared.Exceptional
end

