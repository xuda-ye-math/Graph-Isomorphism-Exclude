module

public import GIReduce.Vector.Affine.SingleExponential.Scalar
public import GIReduce.Vector.Affine.Entries.Homogeneous
public import GIReduce.Bound.Small.Faithful

@[expose] public section

/-!
# A homogeneous line in the permutation image of a local factor

The entire chart image acts on the component. This includes any
outer automorphisms carried by the label stabilizer. The proof
uses an arbitrary section, but the action agrees with every lift,
in particular with the paired sift in the displayed numbering.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful GI.Position.Batches
open Module
open scoped GI.Auxiliary.Scalar

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed} {i : w.Index}

namespace Chart

variable (C : w.Chart i) (v t : w.system.Component i)

def sectionOf (g : C.map.range) : w.labels.stabilizer i :=
  Classical.choose g.property

theorem section_spec (g : C.map.range) : C.map (C.sectionOf g) = g.val :=
  Classical.choose_spec g.property

def lineAction : ProjectiveRight (ZMod p) C.map.range (w.system.Component i × ZMod p) where
  act g := (w.columns i).equiv (C.sectionOf g)
  act_mul g h := by
    refine ⟨1,fun z => ?_⟩
    rw [Units.val_one,one_smul]
    change (w.columns i).act _ _ = (w.columns i).act _ ((w.columns i).act _ _)
    rw [← (w.columns i).act_mul]
    exact w.same_columns i C (by rw [map_mul,C.section_spec,C.section_spec,C.section_spec]; rfl) _

theorem columns_of_lift (g : C.map.range) (r : w.labels.stabilizer i)
    (e : C.map r = g.val) (z : w.system.Component i × ZMod p) :
    C.lineAction.act g z = (w.columns i).act r z :=
  w.same_columns i C ((C.section_spec g).trans e.symm) _

def lineContext :
    Context (ZMod p) C.map.range (w.system.Component i × ZMod p) (ZMod p) where
  action := C.lineAction
  one z := (C.columns_of_lift 1 1 (map_one C.map) z).trans ((w.columns i).act_one z)
  commutes g z c := map_smul (C.lineAction.act g) c z

def auxiliary :
    GI.Auxiliary.Input (ZMod p) C.map.range (Fin C.n) (w.system.Component i × ZMod p)
      (ZMod p) where
  letters := Positions.numbers C.n
  action := C.map.range.subtype
  faithful := C.map.range.subtype_injective
  gens := (w.localGens i).map C.map.rangeRestrict
  top := by
    rw [listGroup_map,w.localGens_eq,Subgroup.map_top_of_surjective _
      C.map.rangeRestrict_surjective]
  D := C.lineContext
  m := 1
  n := (w.columnRows i).length + 1
  a := Basis.singleton (Fin 1) (ZMod p)
  b := w.columnBasis i
  source := [(v,1)]
  target := [(t,1)]

theorem auxiliary_iff (g : C.map.range) :
    g ∈ (C.auxiliary v t).solutions ↔ (w.localAction i).act v (C.sectionOf g) = t := by
  change C.lineContext.aligns (rowSpan (ZMod p) (w.graphRows i v 0))
    (rowSpan (ZMod p) (w.graphRows i t 0)) g ↔ _
  rw [GI.Auxiliary.Scalar.aligns,w.graphRows_span,w.graphRows_span]
  exact (w.system.localLinear i).homogenize_iff _ (w.system.local_cocycle i x.cocycle)
    v t (C.sectionOf g)

theorem auxiliary_exact :
    C.map.range.subtype '' (C.auxiliary v t).solutions = C.fiber v t := by
  ext g
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨C.sectionOf r,(C.auxiliary_iff v t r).mp hr,C.section_spec r⟩
  · rintro ⟨r,hr,rfl⟩
    refine ⟨C.map.rangeRestrict r,(C.auxiliary_iff _ _ _).mpr ?_,rfl⟩
    exact (C.same v (C.section_spec _)).trans hr

end Chart
end GI.Vector.Affine.Job.Seed
