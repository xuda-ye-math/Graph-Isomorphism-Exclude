module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Input

@[expose] public section

/-!
# The concrete bounded job for an evaluation test
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open GI.Primitive
open scoped GI.Position.Batches.Evaluation

namespace Cell

variable (x : Cell)

scoped instance smallModule : Module (ZMod x.p) x.V :=
  Module.compHom x.V (algebraMap (ZMod x.p) x.F)

scoped instance smallTower : IsScalarTower (ZMod x.p) x.F x.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev widened := x.D.widen (Nat.le_add_right x.ℓ (height x.size))
abbrev bases := Evaluation.ordered x.e x.D.basis

def base : Prime.Base where
  G := x.G
  ι := x.ι
  P := x.Y.Point
  points := x.widened.pointType
  p := x.p
  b := x.points
  v := x.v
  s := x.size
  ℓ := x.ℓ
  positive := x.positive

abbrev node :=
  letI := x.widened.pointType
  x.widened.evaluationNode x.bases x.source x.target 1

def job : Prime.Job :=
  ⟨x.base,⟨x.node,(height_bound x.size).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ x.ℓ))⟩⟩

theorem good (hg : Gamma x.d (x.Y.outer x.D.map.range.subtype).range)
    (hd : x.d.factorial ≤ 2^x.ℓ) : x.job.a.Good :=
  ⟨le_rfl,Pick.SimpleBound.gamma hg hd⟩

theorem ordered : Order.HasOrder x.job.a := by
  change x.order.points.map (Ordered.index x.order) = List.finRange x.order.points.length
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange]
  intro j h _
  rw [List.getElem_map,List.getElem_finRange]
  exact (Ordered.index x.order).apply_symm_apply ⟨j,by simpa only [List.length_map] using h⟩

end Cell

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

