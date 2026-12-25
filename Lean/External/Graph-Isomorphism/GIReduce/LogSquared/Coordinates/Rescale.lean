module

public import GIReduce.LogSquared.Coordinates.Stationary
public import GITheory.LogSquared.Models.Selected

@[expose] public section

/-!
# Preservation of representative lists under projectively equivalent lifts
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

variable {A B : Type} [Group A] [Group B]
    {R : ProjectiveRight E A V} {Q : ProjectiveRight E B V}

/-- Each action on a slot must be realized by a projective matrix of the
identified automorphism group. The choice of scalar is unrestricted. -/
def Realized (R : ProjectiveRight E A V) (Q : ProjectiveRight E B V) : Prop :=
  ∀ a, ∃ b, ∃ c : Eˣ, ∀ x, R.act a x = (c : E) • Q.act b x

theorem Realized.dual (h : Realized R Q) : Realized (dualAction R) (dualAction Q) := by
  intro a
  obtain ⟨b,c,hc⟩ := h a
  refine ⟨b,c⁻¹,fun f => ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (R.act a).surjective x
  rw [LinearMap.smul_apply,dual_apply,dual_apply,LinearEquiv.symm_apply_apply,hc,map_smul,
    LinearEquiv.symm_apply_apply,map_smul,Units.val_inv_eq_inv_val,inv_smul_smul₀ c.ne_zero]

theorem Realized.square (h : Realized R Q) : Realized (squareRight R) (squareRight Q) := by
  intro a
  obtain ⟨b,c,hc⟩ := h a
  exact ⟨b,c*c,proportional_square _ _ c hc⟩

theorem Realized.transfer (h : Realized R Q) {s : List V} {n : ℕ}
    (hs : FullList Q n s) : FullList R n s := by
  refine ⟨hs.size,hs.nonzero,hs.distinct,hs.spans,?_⟩
  intro L hL a
  obtain ⟨b,c,hc⟩ := h a
  have he := hs.invariant L hL b
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hL
  rw [line_move] at he ⊢
  have hl : E ∙ Q.act b x = E ∙ R.act a x :=
    span_singleton_eq_span_singleton.mpr ⟨c,(hc x).symm⟩
  rwa [← hl]

theorem Realized.fourth (h : Realized R Q) {s : List (Fourth E (Dual E V))}
    (hs : FourthLines Q s) : FourthLines R s :=
  h.dual.square.square.transfer hs

end GI.LogSquared.Coordinates

