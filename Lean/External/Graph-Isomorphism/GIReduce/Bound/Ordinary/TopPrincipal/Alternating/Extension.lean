module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Pieces

@[expose] public section

/-!
# Extensions to groups of letter permutations

The lifts of the extension may disagree by arbitrary units with
the lifts used to construct the slot. The same kernel family still
transforms under inverse images of the retained letter sets.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating.Slot

open GI.FiniteAlgebra Equiv

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (S : Slot F V) (J : Subgroup (Perm S.Ω))

structure Extension where
  full : alternatingGroup S.Ω ≤ J
  τ : ProjectiveRight F J V
  agrees : ∀ a : alternatingGroup S.Ω, ∃ c : Fˣ, ∀ v,
    τ.act (Subgroup.inclusion full a) v = (c : F) • S.ρ.act a v

namespace Extension

variable {S J} (D : S.Extension J)

theorem intertwines (g : J) : Intertwines S.ρ S.ρ g.val.symm (D.τ.act g) := by
  have h (a : alternatingGroup S.Ω) : Subgroup.inclusion D.full a * g =
      g * Subgroup.inclusion D.full (g.val.symm.altCongrHom a) := by
    apply Subtype.ext
    ext x
    change a.val (g.val x) = g.val ((g.val.symm.altCongrHom a).val x)
    rw [altCongrHom_apply_coe,permCongr_apply,symm_symm,g.val.apply_symm_apply]
  intro a
  obtain ⟨u,hu⟩ := D.agrees a
  obtain ⟨w,hw⟩ := D.agrees (g.val.symm.altCongrHom a)
  obtain ⟨c,hc⟩ := intertwines_of_extension D.τ (Subgroup.inclusion D.full) g g.val.symm h a
  refine ⟨u⁻¹*(c*w),fun v => ?_⟩
  change ∀ v, D.τ.act g (D.τ.act (Subgroup.inclusion D.full a) v) =
    (c : F) • D.τ.act (Subgroup.inclusion D.full (g.val.symm.altCongrHom a)) (D.τ.act g v) at hc
  rw [Units.val_mul,Units.val_mul,mul_smul,mul_smul,← hw,← hc,hu,map_smul,← mul_smul,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

def labels : RightAction J S.Label where
  act B g := S.move S (D.intertwines g) B
  act_one B := by
    apply Subtype.ext
    ext x
    simp only [move_val,Finset.mem_map_equiv]
    rfl
  act_mul B g h := by
    apply Subtype.ext
    ext x
    simp only [move_val,Finset.mem_map_equiv]
    rfl

theorem labels_mem (B : S.Label) (g : J) (x : S.Ω) :
    x ∈ (D.labels.act B g).val ↔ g.val x ∈ B.val := Finset.mem_map_equiv

theorem transport (B : S.Label) (g : J) (v : V) :
    S.pieces.q (D.labels.act B g) (D.τ.act g v) = 0 ↔ S.pieces.q B v = 0 := by
  rw [S.q_zero,S.q_zero]
  exact (D.intertwines g).mem_iff B.val v

theorem complement (B : S.Label) (g : J) (a : alternatingGroup S.Ω)
    (he : a.val = g.val) (ha : a ∈ unused B.val) :
    ∃ c : Fˣ, ∀ v, S.pieces.q B (D.τ.act g v) = (c : F) • S.pieces.q B v := by
  obtain ⟨u,hu⟩ := D.agrees a
  obtain ⟨c,hc⟩ := S.scalar B a ha
  have h : Subgroup.inclusion D.full a = g := Subtype.ext he
  refine ⟨u*c,fun v => ?_⟩
  rw [← h,hu,map_smul,hc,Units.val_mul,mul_smul]

end Extension
end GI.Vector.Coordinates.Alternating.Slot
