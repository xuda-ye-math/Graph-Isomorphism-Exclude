module

public import Isomorphism.LogSquared.FrameRAM.SummandCutImage
public import GIReduce.LogSquared.Positions.TreePassiveRoundSelectedPrime

@[expose] public section

/-! # Identify the common characteristic and the primary defect before forming pairs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
variable (s : Division) (main : CFSG) (c : CoverFacts) (cp : s.v.v.P.inPrime s.v.p)

abbrev pick (j : s.live) := pickedModel s.P s.table 512 j
abbrev width (j : s.live) := pickedWidth s.P s.table 512 j

include main c in
theorem verified (j : s.live) : Models.Ready (s.table j.val).all (s.pick j) :=
  picked_ready s.P main s.table 512 c j

theorem radical : Group.IsSolvable s.q.ker := by
  rw [q,MatrixImage.ker]
  exact MatrixImage.radical s.v s.hs s.gap

include main c cp in
theorem native :
    IsPGroup s.v.p (jointDefect s.π s.depth) ∧
    ∀ j : s.live, (s.pick j).1.val.p = s.v.p := by
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  let _ : ∀ i, Finite (s.v.axes.E i) := s.v.v.P.fields
  let _ : ∀ i, CharP (s.v.axes.E i) s.v.p := cp
  let _ := s.radical
  let _ : Group.IsSolvable s.v.passiveMap.range := s.hs
  have h := labeled s.v.v.P.L s.v.v.q.incl s.v.v.q.injective
  exact ⟨selected_primary s.q (MatrixImage.onto s.v) s.P s.v.axes main
    s.v.v.P.width s.table 512 s.v.passiveMap (label s.v.v.q.incl) h c le_rfl
    (degree_depth s.v.panelDomain),
    picked_characteristic s.q (MatrixImage.onto s.v) s.P s.v.axes main
      s.v.v.P.width s.table 512 s.v.passiveMap (label s.v.v.q.incl) h c le_rfl⟩

def model (main : CFSG) (c : CoverFacts) (cp : s.v.v.P.inPrime s.v.p) (j : s.live) :
    NaturalCover (simpleType s.P j.val) s.v.p (s.width j) :=
  let M := (s.verified main c j).readCover
  { M with
    characteristic := Eq.mp (congrArg (CharP M.field) ((s.native main c cp).2 j)) M.characteristic }
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
