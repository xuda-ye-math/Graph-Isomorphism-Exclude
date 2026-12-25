module

public import GIReduce.LogSquared.Positions.TreePieces

@[expose] public section

/-!
# Preliminary rejection and exact translation to one common orbit span
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

theorem included : K ≤ R.batchGroup ⊤ (R.orbitSpan K x) := by
  intro g hg
  exact ⟨Subgroup.mem_top _,1,by rw [R.move_basic,R.orbitSpan_preserved K x g hg]⟩

variable [K.Normal]

theorem carry (g : S) (c : Cˣ) :
    (R.orbitSpan K x).map (R.move g c).toLinearMap = R.orbitSpan K (R.move g c x) :=
  R.orbitSpan_map K x c (fun v hv => Subgroup.Normal.conj_mem' inferInstance v hv g)
    (fun v hv => Subgroup.Normal.conj_mem v hv g)

theorem necessary :
    mixedSet R.action C x y ⊆ fiber R (R.orbitSpan K x) (R.orbitSpan K y) := by
  rintro g ⟨c,hc⟩
  change R.move g c x = y at hc
  exact ⟨c,(carry R K x g c).trans (congrArg (R.orbitSpan K) hc)⟩

variable {g : S} {c : Cˣ} (ha : (R.orbitSpan K x).map (R.move g c).toLinearMap =
    R.orbitSpan K y)

include ha in
theorem common :
    R.orbitSpan K ((R.move g c).symm y) = R.orbitSpan K x := by
  obtain ⟨d,hd⟩ := R.move_inv g c
  have he := carry R K y g⁻¹ d
  rw [← hd] at he
  exact he.symm.trans (carry_inv ha)

omit [K.Normal] in
theorem shifted (g : S) (c : Cˣ) (h : S) :
    h*g ∈ mixedSet R.action C x y ↔ h ∈ mixedSet R.action C x ((R.move g c).symm y) := by
  constructor
  · rintro ⟨v,hv⟩
    change R.move (h*g) v x = y at hv
    obtain ⟨d,hd⟩ := R.move_inv g c
    obtain ⟨w,hw⟩ := R.move_mul (h*g) g⁻¹ v d
    rw [mul_inv_cancel_right,← hd] at hw
    exact ⟨w,show R.move h w x = _ by rw [← hw,LinearEquiv.trans_apply,hv]⟩
  · rintro ⟨v,hv⟩
    change R.move h v x = (R.move g c).symm y at hv
    obtain ⟨w,hw⟩ := R.move_mul h g v c
    exact ⟨w,show R.move (h*g) w x = y by
      rw [← hw,LinearEquiv.trans_apply,hv,LinearEquiv.apply_symm_apply]⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

