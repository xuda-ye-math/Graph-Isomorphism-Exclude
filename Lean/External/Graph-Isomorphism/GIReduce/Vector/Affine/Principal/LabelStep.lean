module

public import GIReduce.Vector.Affine.Principal.FieldStep

@[expose] public section

/-!
# Computing one label-stabilizer restriction

The rows and probes of the chosen summand are just projected generators
and restricted probes. Neither list grows during a restriction.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open Solvable

variable {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}
    (h : N.action.Normalizes B) (b : Label B)

def partCoords (N : Frame.{0,0} p P d) {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}
    (b : Label B) : Coordinates (ZMod p) (part b) where
  gens := N.coords.gens.map b.val.val.rangeRestrict
  tests := N.coords.tests.map fun t => t.comp (part b).subtype
  spans := by
    rw [Coordinates.rowSpan_image,N.coords.spans,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (fun w => ⟨w.val,Subtype.ext (part_fixed b w.property)⟩)
  separates v hv := Subtype.ext
    (N.coords.separates v.val fun t ht => hv _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

variable [Fintype (Label B)] [Nontrivial (Label B)]

def labelStepOfList (s : List N.G) (hL : listGroup s = (N.action.onLabels h).stabilizer b)
    (hS : s.length ≤ Fintype.card P ^ 2) (hle : N.action.intertwiners ⊤ ≤ B)
    (hs : N.action.Simple) (hn : 0 < N.dimension) : N.StrictRestriction := by
  let R := N.restrict s
  have hp : R.action.Stable (part b) := by
    intro g
    change N.action.subspaces.act (part b) g.val = _
    have he : (N.action.onLabels h).act b g.val = b := hL.le g.property
    rw [part,N.action.move_range h,he]
    rfl
  let τ := R.action.subaction (part b) hp
  have hτ (g : listGroup s) (v : part b) : (τ.act g v).val = N.action.act g.val v.val := rfl
  let C := R.change τ (N.partCoords b) (R.action.factors_subaction _ hp)
  refine {
    child := C
    embed := (listGroup s).subtype
    faithful := (listGroup s).subtype_injective
    compatible := fun _ => rfl
    points := rfl
    short := (N.restrict_short s).le.trans (hS.trans (le_max_right _ _))
    narrow := ?_
    project := b.val.val.rangeRestrict
    onto := (fun w => ⟨w.val,Subtype.ext (part_fixed b w.property)⟩)
    equivariant := ?_
    kernel := ?_
    simple := N.action.simple_part h b hs hL τ hτ
    positive := C.dimension_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (part_nonzero b))
    weight := ?_
    strict := ?_ }
  · change max (N.partCoords b).gens.length (N.partCoords b).tests.length ≤ _
    simp only [partCoords,List.length_map]
    exact le_rfl
  · intro g v
    have he : (N.action.onLabels h).act b g.val = b := hL.le g.property
    have hx : N.action.onEnd.act g.val b.val.val = b.val.val :=
      congrArg (fun z : Label B => z.val.val) he
    exact Subtype.ext (LinearMap.congr_fun ((N.action.conjugate_fixed _ _).mp hx).symm v)
  · erw [Subgroup.range_subtype,hL]
    intro g hg
    exact Subtype.ext (Subtype.ext (N.trivial_conjugate hg b.val.val))
  · erw [Subgroup.range_subtype]
    exact N.action.weight_part h b hs (N.commutant_field hs hn) hle hL τ hτ
  · erw [Subgroup.range_subtype,hL]
    exact N.action.part_index_two h b hs

variable [DecidableEq P] [DecidableEq (Label B)]

def labelStep (hle : N.action.intertwiners ⊤ ≤ B) (hs : N.action.Simple)
    (hn : 0 < N.dimension) : N.StrictRestriction :=
  let s := Sift.stabilizerList (N.action.onLabels h) b N.gens
  labelStepOfList h b (N.domain.reduce s)
    (by rw [N.domain.reduce_eq,show s = _ from rfl,Sift.stabilizerList_correct,N.generated,top_inf_eq])
    (N.domain.reduce_bound _) hle hs hn

end GI.Vector.Affine.Frame
