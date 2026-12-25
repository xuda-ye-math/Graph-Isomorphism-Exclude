module

public import Isomorphism.LogSquared.LightRAM.Launch
public import GIReduce.LogSquared.Positions.FieldSolver
public import GIReduce.Vector.SingleExponential.Anchors

@[expose] public section

/-! # Inheritance of the chosen auxiliary solver and physical point order -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite

abbrev Job.faithful (j : Job) :=
  Function.Injective (GI.Position.Batches.Context.coeffAction j.B.F j.N.C j.N.V)

structure Valid (aux : Solver) (j : Job) : Prop where
  chosen : @Eq (GI.Auxiliary.Solver.{0,0} j.B.F) j.aux (SpanField.extend j.B.e (aux j.B.p))
  tracked : j.tracked
  regular : Anchored j.N.R.domain
  faithful : j.faithful
  ordered : Order.HasOrder j.x
  frame : Function.Injective j.frame

variable {aux : Solver} {j k : Job}

theorem Job.below_faithful (j : Job) (i : j.Index) (q : j.N.Vector j.z.p i)
    (v : j.N.Valid j.z.p i q) (c : j.N.Coefficients j.z.p i q) :
    (j.below i q v c).faithful := by
  intro b a h
  apply unop_injective
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro y
  exact DFunLike.congr_fun h y

namespace Valid

variable (h : Valid aux j)
include h

theorem child (e : k ∈ j.children) : Valid aux k := by
  obtain ⟨i,q,v,c,rfl,_⟩ := j.edge e
  refine ⟨h.chosen,j.A.child_matches j.z h.tracked j.z.p i q v c,
    Anchored.child j.N.R h.regular j.z.p i,j.below_faithful i q v c,h.ordered,?_⟩
  exact fun _ _ he => Subtype.ext (h.frame he)

theorem reached (v : (machine Job.packet).Visit j k) : Valid aux k := by
  induction v with
  | root => exact h
  | child _ step ih =>
    simp only [machine] at step
    exact ih.child step

end Valid

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
