module

public import GIReduce.Bound.Height.Rows.Source

@[expose] public section

/-!
# Orbits of simple positions and the row display

The kernel over the aligned top acts on the simple positions.
Number its orbits and assign each symbol to the orbit of its position.
The formula for orbit membership uses ambient conjugation, accounting
for the inverse in the conversion to a right action.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Faithful.Rows GI.Tables.Fixed Function

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool)

noncomputable def positions := RightAction.ofPerm ((F.numberedPositions b).comp x.D.subtype)

noncomputable def points := RightAction.ofPerm ((F.numberedMarks b).comp x.D.subtype)

noncomputable def layer : OrbitLayer (x.positions b) x.S :=
  OrbitLayer.build (x.positions b) x.kernelList x.kernel_eq

abbrev Row := Fin (x.layer b).count

noncomputable def rowOf (a : F.Active b) : x.Row b := (x.layer b).layer.parent (F.positionNumber b a)

noncomputable def origin (r : x.Row b) : F.Active b := (F.positionNumber b).symm ((x.layer b).child r)

theorem row_origin (r : x.Row b) : x.rowOf b (x.origin b r) = r := by
  rw [rowOf,origin,Equiv.apply_symm_apply,OrbitLayer.child_parent]

theorem positions_act (g : x.D) (a : F.Active b) :
    (x.positions b).act (F.positionNumber b a) g =
      F.positionNumber b (F.activeSlots b g.val⁻¹ a) := by
  change (F.numberedPositions b g.val)⁻¹ _ = _
  rw [← map_inv,F.numberedPositions_apply]

theorem points_act (g : x.D) (p : F.Mark b) :
    (x.points b).act (F.markNumber b p) g = F.markNumber b (F.marked b g.val⁻¹ p) := by
  change (F.numberedMarks b g.val)⁻¹ _ = _
  rw [← map_inv,F.numberedMarks_apply]

theorem row_act (g : x.D) (a : F.Active b) :
    x.rowOf b (F.activeSlots b g.val⁻¹ a) = (x.layer b).action.act (x.rowOf b a) g := by
  rw [rowOf,← x.positions_act,(x.layer b).layer.respects]
  rfl

theorem same_row (a c : F.Active b) :
    x.rowOf b a = x.rowOf b c ↔ ∃ g : x.S, F.activeSlots b g.val.val a = c := by
  rw [rowOf,rowOf,(x.layer b).same]
  constructor
  · rintro ⟨g,hg,he⟩
    rw [x.positions_act] at he
    exact ⟨⟨g⁻¹,x.S.inv_mem hg⟩,(F.positionNumber b).injective he⟩
  rintro ⟨g,he⟩
  refine ⟨g.val⁻¹,x.S.inv_mem g.property,?_⟩
  rw [x.positions_act,Subgroup.coe_inv,inv_inv,he]

noncomputable def owner (i : Fin (F.markCount b)) := x.rowOf b ((F.markNumber b).symm i).1

theorem owner_number (p : F.Mark b) :
    x.owner b (F.markNumber b p) = x.rowOf b p.1 := by
  rw [owner,Equiv.symm_apply_apply]

theorem covers : Surjective (x.owner b) := by
  intro r
  let p : F.Mark b := ⟨x.origin b r,⟨0,(F.alphabet _).positive⟩⟩
  exact ⟨F.markNumber b p,(x.owner_number b p).trans (x.row_origin b r)⟩

theorem equivariant (i : Fin (F.markCount b)) (g : x.D) :
    x.owner b ((x.points b).act i g) = (x.layer b).action.act (x.owner b i) g := by
  obtain ⟨p,rfl⟩ := (F.markNumber b).surjective i
  rw [x.points_act,x.owner_number,x.owner_number,F.marked_slot,x.row_act]

noncomputable def display : Display x.D x.S where
  n := F.markCount b
  k := (x.layer b).count
  points := x.points b
  rows := (x.layer b).action
  owner := x.owner b
  onto := x.covers b
  equivariant := x.equivariant b
  trivial := (x.layer b).kernel

theorem points_class : GammaHat d (x.points b).toPerm.range := by
  rw [points,RightAction.toPerm_ofPerm]
  have h : ((F.numberedMarks b).comp x.D.subtype).range ≤ (F.numberedMarks b).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  exact GammaHat.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective _)
    (F.numberedMarks_class b)

theorem points_ker (g : x.D) :
    (x.points b).toPerm g = 1 ↔ ∀ w : j.cover.group, w ∈ (F.partSlice (some b)).group →
      j.cover.project (g.val * w * g.val⁻¹) = j.cover.project w := by
  rw [points,RightAction.toPerm_ofPerm,MonoidHom.comp_apply,Subgroup.subtype_apply,
    ← MonoidHom.mem_ker,F.numberedMarks_ker,MonoidHom.mem_ker,F.marked_iff]

end GI.Faithful.Ordinary.Frame.RowSource
