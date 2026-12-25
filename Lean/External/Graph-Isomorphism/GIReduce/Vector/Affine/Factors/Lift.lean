module

public import GIReduce.Vector.Affine.Factors.Labels
public import GITheory.Vector.Affine.Table

@[expose] public section

/-!
# Lifting all direct factors simultaneously

Lifts meet on the silent denominator. Perfectness and commutation
are needed only after projecting to the chief section. The label
action is the actual computed conjugation action.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

abbrev q := QuotientGroup.mk' w.B

def image (i : w.Index) : Subgroup (N.G ⧸ w.B) := (w.factor i).map w.S.subtype

def lift (i : w.Index) : Subgroup N.G := (w.image i).comap w.q

theorem lift_image (i : w.Index) : (w.lift i).map w.q = w.image i :=
  map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _

theorem lower_le (i : w.Index) : w.B ≤ w.lift i :=
  (QuotientGroup.ker_mk' _).ge.trans (w.q.ker_le_comap _)

theorem upper_le (i : w.Index) : w.lift i ≤ w.U := by
  have he : w.S.comap w.q = w.U := by
    change (w.U.map w.q).comap w.q = _
    rw [comap_map_eq,show w.q.ker = w.B from QuotientGroup.ker_mk' _,sup_eq_left.mpr w.chief.strict.le]
  exact (comap_mono (f := w.q) (map_subtype_le (w.factor i))).trans he.le

theorem perfect_mod (i : w.Index) : w.lift i ≤ ⁅w.lift i,w.lift i⁆ ⊔ w.B := by
  have he : ⁅w.lift i,w.lift i⁆.map w.q = w.image i := by
    rw [map_commutator,w.lift_image,image,← map_commutator,Subgroup.commutator_eq_self]
  have hl := congrArg (Subgroup.comap w.q) he
  rw [comap_map_eq,show w.q.ker = w.B from QuotientGroup.ker_mk' _] at hl
  exact hl.ge

theorem span : (⨆ i, w.factor i) = ⊤ := by
  apply Component.spans_conjugates w.point w.spans
  intro k
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective w.B k⁻¹
  apply le_iSup w.factor (w.label g)
  have hx := w.shifted_mem g
  rw [shift,hg,inv_inv] at hx
  exact hx

theorem together : (⨆ i, w.lift i) = w.U := by
  refine le_antisymm (iSup_le w.upper_le) ?_
  have hm : (⨆ i, w.lift i).map w.q = w.S := by
    rw [Subgroup.map_iSup]
    simp_rw [w.lift_image,image]
    rw [← Subgroup.map_iSup,w.span,Subgroup.map_top,subtype_range]
  have hb : w.B ≤ ⨆ i, w.lift i := (w.lower_le _).trans (le_iSup w.lift (w.label 1))
  have hl : w.U.map w.q ≤ (⨆ i, w.lift i).map w.q := hm.ge
  rwa [map_le_iff_le_comap,comap_map_eq,show w.q.ker = w.B from QuotientGroup.ker_mk' _,
    sup_eq_left.mpr hb] at hl

theorem normalized (i : w.Index) : w.U ≤ normalizer (w.lift i : Set N.G) := by
  apply le_normalizer_iff.mpr
  intro u hu a ha
  change w.q (u*a*u⁻¹) ∈ w.image i
  rw [map_mul,map_mul,map_inv]
  have h : w.q u ∈ w.S := mem_map_of_mem _ hu
  have he : w.q u ∈ normalizer (w.image i : Set (N.G ⧸ w.B)) :=
    le_normalizer_map w.S.subtype
      ⟨⟨_,h⟩,(Subgroup.normalizer_eq_top (w.factor i)).ge (Subgroup.mem_top _),rfl⟩
  exact (mem_normalizer_iff.mp he _).mp ha

theorem map_image (i : w.Index) (g : N.G) :
    w.image (w.labels.act i g) = (w.image i).map (MulAut.conj (w.q g)⁻¹).toMonoidHom := by
  rw [image,w.factor_act,Subgroup.map_map,image,Subgroup.map_map]
  rfl

theorem moves (i : w.Index) (g a : N.G) :
    a ∈ w.lift i ↔ g⁻¹*a*g ∈ w.lift (w.labels.act i g) := by
  rw [lift,lift,mem_comap,mem_comap,w.map_image,map_mul w.q,map_mul w.q,map_inv w.q,mem_map_equiv]
  have he : (w.q g)⁻¹*w.q a*w.q g = MulAut.conj (w.q g)⁻¹ (w.q a) := by
    rw [MulAut.conj_apply,inv_inv]
  rw [he,MulEquiv.symm_apply_apply]

end GI.Vector.Affine.Job.Seed
