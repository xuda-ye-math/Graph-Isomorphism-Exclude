module

public import Isomorphism.LogSquared.FrameRAM.Check
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreServe
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreColumns
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreImage
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreBoth

@[expose] public section

/-! # Linearize one solvable subgroup on the original numbered domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction

structure Leaf where
  a : Node
  K : Subgroup a.H
  solvable : Group.IsSolvable K
  gens : List K
  top : listGroup gens = ⊤
  target : a.V

namespace Leaf
variable (s : Leaf)

abbrev act := s.a.act.comp s.K.subtype
theorem faithful : Function.Injective s.act := s.a.faithful.comp s.K.subtype_injective
abbrev dec : DecidableEq s.K := s.faithful.decidableEq
attribute [local instance] dec

abbrev lifted := s.a.v.q.task.action.comap s.K.subtype

def question : LinearQuestion s.a.F s.K (End s.a.F s.a.V) (Fin s.a.degree) where
  solvable := s.solvable
  generators := s.gens
  generated := s.top
  faithful := RightAction.ofPerm s.act
  injective := by rw [RightAction.toPerm_ofPerm]; exact s.faithful
  points := List.finRange _
  complete := List.mem_finRange
  dimension := s.a.B.n*s.a.B.n
  basis := unitsBasis s.a.B.space
  action := s.lifted.conjugation
  source := ProjectiveRight.endRows s.a.B.space (s.a.orbit s.a.left)
  target := ProjectiveRight.endRows s.a.B.space (s.a.orbit s.target)

abbrev wanted := mixedSet s.lifted s.a.C s.a.left s.target

theorem exact_set : s.question.solutions = s.wanted := by
  rw [wanted,mixedSet_eq s.lifted s.a.B.coeff (fun g => s.a.v.q.task.commutes g.val)]
  exact Set.ext fun g => s.lifted.endRows_iff s.a.B.space _ _ g

abbrev job : LinearRAM.Job :=
  let d := Coordinates.readBasis s.a.B.field
  let b := Coordinates.readBasis s.question.basis
  { p := s.a.p
    P := Fin s.a.degree
    N := s.question.frame d b
    n := s.a.degree
    e := Equiv.refl _
    order := by simp; rfl
    request := s.question.task d b }

theorem numbered : s.job.act = s.act := by
  apply MonoidHom.ext
  intro g
  change (RightAction.ofPerm s.act).toPerm g = s.act g
  rw [RightAction.toPerm_ofPerm]

end Leaf

end GI.LogSquared.FrameRAM
end
