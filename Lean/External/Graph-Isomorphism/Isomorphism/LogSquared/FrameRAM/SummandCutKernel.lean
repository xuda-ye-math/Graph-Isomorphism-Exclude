module

public import Isomorphism.LogSquared.FrameRAM.SummandCutNative
public import GIReduce.LogSquared.Positions.TreePassiveRoundPickedKernel

@[expose] public section

/-! # Price the lifted groups over the original numbered action -/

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
    (facts : PolarFacts)

attribute [local instance] jointDefect_normal

theorem perfect (j : s.live) : Group.IsPerfect (s.lift j) := by
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  exact liftImage_perfect s.π _ j (degree_depth (s.v.panelDomain.restrict s.group))

include main c facts in
theorem four (j : s.live) (M) (hM : (s.pick j).2 = .quad M) :
    Nat.card (imageRead s.π s.depth j).ker ≤ 4 := by
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  let _ := s.perfect j
  exact Ready.polar_four facts (s.verified main c j) M hM
    (imageRead s.π _ j) (image_onto s.π s.onto _ j) (image_central s.π _ j)

include main c facts in
theorem kernel (j : s.live) : Nat.card (imageRead s.π s.depth j).ker ≤
    Nat.card (s.model main c cp j).field ^ ((s.model main c cp j).dimension*1) := by
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  exact picked_kernel_four s.q (MatrixImage.onto s.v) s.P main s.table 512 c
    (s.model main c cp) (s.v.panelDomain.restrict s.group) j (s.four main c facts j)

include main c cp facts in
theorem budget (j : s.live) : Nat.card (s.lift j) ≤ (s.table j.val).rows.length ^ 65 := by
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  have h := imageStop (X := Fin s.v.degree) s.π s.onto (s.model main c cp)
    (s.kernel main c cp facts) j
  rw [CoverTable.length]
  exact h
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
