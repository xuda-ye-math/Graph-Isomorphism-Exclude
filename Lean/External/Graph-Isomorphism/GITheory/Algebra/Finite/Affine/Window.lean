module

public import GITheory.Algebra.Finite.FixedQuotient

@[expose] public section

/-!
# Projection classes between fixed endpoints

For a subspace A and a cut U, work on the interval from A ∩ U to
A + U. An operator is a lift of the projection if, on A + U, its
output is in A and its error is in U. Two lifts for A differ by an
operator carrying A + U into A ∩ U. Once both endpoints are fixed,
the class of the projection determines A.
-/

namespace GI.FiniteAlgebra

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

def window (R L : Submodule F V) : Submodule F (End F V) where
  carrier := {T | ∀ v ∈ R, T v ∈ L}
  zero_mem' _ _ := L.zero_mem
  add_mem' h k v hv := L.add_mem (h v hv) (k v hv)
  smul_mem' c _ h v hv := L.smul_mem c (h v hv)

def Projects (U A : Submodule F V) (T : End F V) : Prop :=
  ∀ v ∈ A ⊔ U, T v ∈ A ∧ v - T v ∈ U

namespace Projects

variable {U A B : Submodule F V} {T S : End F V}

theorem exists_for (U A : Submodule F V) : ∃ T, Projects U A T := by
  let d := A.subtype.coprod U.subtype
  obtain ⟨r,hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨_,⟨z,rfl⟩⟩
      exact ⟨z,rfl⟩))
  obtain ⟨e,he⟩ := r.exists_extend
  let T := A.subtype.comp ((LinearMap.fst F A U).comp e)
  refine ⟨T,fun v hv => ⟨(e v).1.property,?_⟩⟩
  have hm : v ∈ d.range := by
    rw [show d = _ from rfl,LinearMap.range_coprod,Submodule.range_subtype,
      Submodule.range_subtype]
    exact hv
  have he' : e v = r ⟨v,hm⟩ := LinearMap.congr_fun he ⟨v,hm⟩
  have hsum : (e v).1.val + (e v).2.val = v := by
    change d (e v) = v
    rw [he']
    exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨v,hm⟩)
  change v - (e v).1.val ∈ U
  exact (eq_sub_of_add_eq' hsum).symm ▸ (e v).2.property

theorem determines (ht : Projects U A T) (hs : Projects U B S)
    (hL : A ⊓ U = B ⊓ U) (hR : A ⊔ U = B ⊔ U)
    (h : T-S ∈ window (A ⊔ U) (A ⊓ U)) : A ≤ B := by
  intro v hv
  have hm : v ∈ A ⊔ U := (le_sup_left : A ≤ A ⊔ U) hv
  have he := ht v hm
  have hz : v - T v ∈ A ⊓ U := ⟨A.sub_mem hv he.1,he.2⟩
  have hw : T v - S v ∈ A ⊓ U := h v hm
  have hv' : v - S v ∈ A ⊓ U := by
    simpa only [sub_add_sub_cancel] using (A ⊓ U).add_mem hz hw
  rw [hL] at hv'
  exact (B.sub_mem_iff_left (hs v (hR ▸ hm)).1).mp hv'.1

theorem equal_iff (ht : Projects U A T) (hs : Projects U B S)
    (hL : A ⊓ U = B ⊓ U) (hR : A ⊔ U = B ⊔ U) :
    A = B ↔ T-S ∈ window (A ⊔ U) (A ⊓ U) := by
  constructor
  · rintro rfl v hv
    have he := ht v hv
    have he' := hs v hv
    refine ⟨A.sub_mem he.1 he'.1,?_⟩
    change (T-S) v ∈ U
    simpa only [LinearMap.sub_apply,sub_sub_sub_cancel_left] using U.sub_mem he'.2 he.2
  · intro h
    refine le_antisymm (ht.determines hs hL hR h) (hs.determines ht hL.symm hR.symm ?_)
    rw [← hL,← hR,← neg_sub]
    exact Submodule.neg_mem _ h

end Projects

namespace LinearRight

variable (ρ : LinearRight F G V)

def onEnd : LinearRight F G (End F V) where
  act g := LinearMap.mulLeftRight F (ρ.act g,ρ.act g⁻¹)
  act_one T := LinearMap.ext fun v => by
    change ρ.act 1 (T (ρ.act (1 : G)⁻¹ v)) = T v
    rw [inv_one,ρ.act_one,ρ.act_one]
  act_mul g h T := LinearMap.ext fun v => by
    change ρ.act (g*h) (T (ρ.act (g*h)⁻¹ v)) = ρ.act h (ρ.act g (T (ρ.act g⁻¹ (ρ.act h⁻¹ v))))
    rw [ρ.act_mul,mul_inv_rev,ρ.act_mul]

theorem onEnd_apply (g : G) (T : End F V) (v : V) :
    ρ.onEnd.act g T v = ρ.act g (T (ρ.act g⁻¹ v)) := rfl

theorem window_stable {R L : Submodule F V} (hr : ρ.Stable R) (hl : ρ.Stable L) :
    ρ.onEnd.Stable (window R L) := by
  have h (g : G) : ρ.onEnd.subspaces.act (window R L) g ≤ window R L := by
    rintro _ ⟨T,hT,rfl⟩ v hv
    exact (hl g).le ⟨_,hT _ ((hr g⁻¹).le ⟨v,hv,rfl⟩),rfl⟩
  intro g
  apply le_antisymm (h g)
  have he : ρ.onEnd.subspaces.act (ρ.onEnd.subspaces.act (window R L) g⁻¹) g ≤
      ρ.onEnd.subspaces.act (window R L) g := Submodule.map_mono (h g⁻¹)
  rwa [RightAction.inv_act] at he

theorem move_projection {U A : Submodule F V} (hu : ρ.Stable U) {T : End F V}
    (ht : Projects U A T) (g : G) :
    Projects U (ρ.subspaces.act A g) (ρ.onEnd.act g T) := by
  intro v hv
  have hm : v ∈ (A ⊔ U : Submodule F V).map (ρ.act g) := by
    rw [Submodule.map_sup,← subspaces_act ρ U,hu]
    exact hv
  obtain ⟨w,hw,rfl⟩ := hm
  rw [ρ.onEnd_apply,show ρ.act g⁻¹ (ρ.act g w) = w from ρ.vectors.act_inv w g,← map_sub]
  exact ⟨⟨_,(ht w hw).1,rfl⟩,(hu g).le ⟨_,(ht w hw).2,rfl⟩⟩

end LinearRight
end GI.FiniteAlgebra
