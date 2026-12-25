module

public import GIReduce.Bound.Height.Rows.Section

@[expose] public section

/-!
# Quotient by the inner row

If the projected value of an aligned element is in the original
terminal residual, then its permutation on this row is inner. This
uses only one lift in the whole witness and the selected coordinates
of that lift. Neither the lift nor its other coordinates must belong
to the aligned subgroup.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (b : Bool) (r : x.Row b) (h : x.Contains b)

theorem read_inner (g : x.S) (u : F.Total)
    (he : x.parent b r g = (F.cell (x.slot b r) u).val)
    (a : x.Orbit b r) (w : F.partPre (some b)) :
    F.activeMap b a.val (x.conjugate b g w) =
      F.axisMap a.val.val u * F.activeMap b a.val w * (F.axisMap a.val.val u)⁻¹ := by
  have hv : F.localMap a.val.val.1 (x.place g) = (F.cell a.val.val.1 u).val := by
    rw [x.slot_eq b r _ a.property]
    exact he
  have ht := F.terminalRead_move a.val.val (x.place g) w.val
  have hc : MulAut.conjNormal (F.cell a.val.val.1 u).val (F.cell a.val.val.1 w.val) =
      F.cell a.val.val.1 (u * w.val * u⁻¹) := by
    rw [map_mul,map_mul,map_inv]
    rfl
  rw [hv,hc,F.terminalRead_apply,map_mul,map_mul,map_inv] at ht
  exact ht.symm

theorem inner_of_terminal (g : x.S) (hg : x.parent b r g ∈ F.Residual (x.slot b r)) :
    x.rowMap b r g ∈ x.core b r h := by
  obtain ⟨u,hu⟩ := F.cell_onto (x.slot b r) ⟨x.parent b r g,hg⟩
  have he : x.parent b r g = (F.cell (x.slot b r) u).val := congrArg Subtype.val hu.symm
  obtain ⟨v,hv⟩ := F.toActive_onto b (fun a => F.axisMap a.val u)
  refine ⟨v,x.row_faithful b r h ?_⟩
  apply MulEquiv.ext
  intro y
  obtain ⟨w,rfl⟩ := x.innerMap_onto b r h y
  apply Subtype.ext
  change x.inner b r h v * x.inner b r h w * (x.inner b r h v)⁻¹ =
    x.rowMap b r g * x.inner b r h w * (x.rowMap b r g)⁻¹
  rw [← x.inner_conjugate,← map_inv,← map_mul,← map_mul,x.inner_eq]
  intro a
  rw [map_mul,map_mul,map_inv,x.read_inner b r g u he]
  rw [show F.activeMap b a.val v = F.axisMap a.val.val u from congrFun hv a.val]

theorem upper_section :
    IsSection (F.Upper (x.slot b r)) ((x.P b r) ⧸ x.core b r h) := by
  let f := (QuotientGroup.mk' (F.Residual (x.slot b r))).comp (x.parent b r)
  let q := (QuotientGroup.mk' (x.core b r h)).comp (x.rowMap b r)
  have hq : Surjective q := (QuotientGroup.mk'_surjective _).comp (x.rowMap_onto b r)
  exact section_of_maps f q hq fun g hg =>
    (QuotientGroup.eq_one_iff _).mpr (x.inner_of_terminal b r h g ((QuotientGroup.eq_one_iff _).mp hg))

theorem upper_mass :
    mass ((x.P b r) ⧸ x.core b r h) ≤ mass (F.Upper (x.slot b r)) :=
  mass.of_section (x.upper_section b r h)

end GI.Faithful.Ordinary.Frame.RowSource
