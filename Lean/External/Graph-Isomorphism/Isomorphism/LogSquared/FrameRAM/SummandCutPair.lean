module

public import Isomorphism.LogSquared.FrameRAM.SummandCutKernel
public import Isomorphism.LogSquared.FrameRAM.SummandImageDeck

@[expose] public section

/-! # The actual primary bridge with the computed image tables -/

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
attribute [local instance] jointDefect_normal

def pair (main : CFSG) (c : CoverFacts) (cp : s.v.v.P.inPrime s.v.p)
    (j : s.live) : Paired (simpleType s.P j.val) s.v.p (s.width j) where
  H := s.lift j
  elements := s.elements j
  q := imageRead s.π s.depth j
  onto := image_onto _ s.onto _ _
  central := image_central _ _ _
  model := s.model main c cp j

local notation "pairs" => s.pair main c cp

theorem kernelBound (facts : PolarFacts) (j : s.live) : (pairs j).KernelBound 1 :=
  s.kernel main c cp facts j

def productAxes : Axial pairs s.quotient s.π.ker where
  π := residualRead s.π s.depth
  radical := passiveRadical s.π s.depth
  image := passiveRadical_image s.π s.depth
  put j := (s.lift j).subtype
  perfect := s.perfect
  single j := image_single s.π s.depth j
  silent j := image_silent s.π s.depth j

abbrev product := (s.productAxes main c cp).alpha pairs
abbrev bridgeGroup := bridge s.reduce (s.product main c cp)

theorem surjections :
    Function.Surjective (back s.reduce (s.product main c cp)) ∧
    Function.Surjective (forward s.reduce (s.product main c cp)) ∧
    IsPGroup s.v.p (forward s.reduce (s.product main c cp)).ker := by
  refine ⟨back_onto _ _ ((s.productAxes main c cp).alpha_onto pairs),
    forward_onto _ _ (QuotientGroup.mk'_surjective _),forward_primary _ _ ?_⟩
  rw [reduce,reduceAxes,QuotientGroup.ker_mk']
  exact (s.native main c cp).1
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
