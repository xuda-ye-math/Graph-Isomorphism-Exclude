module

public import Isomorphism.LogSquared.FrameRAM.SummandImageAccess

@[expose] public section

/-! # Realize terminal images over the computed primary quotient -/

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
variable (s : Division)
attribute [local instance] jointDefect_normal

abbrev quotient := Passive.residual s.π s.depth
abbrev reduce : s.group →* s.quotient := reduceAxes s.π s.depth
abbrev lift (j : s.live) := liftImage s.π s.depth j

def task (j : s.live) : Fibre.Task where
  G := s.group
  n := s.v.degree
  f := s.act
  inj := s.v.faithful.comp s.group.subtype_injective
  H := terminalAxis s.π s.depth j
  Q := s.quotient
  π := s.reduce
  l := s.finalRows j
  gen := s.final_eq j

abbrev elements (j : s.live) : CoverTable (s.lift j) := (s.task j).display.table

theorem defect_kernel (l : List s.group) (hl : listGroup l = ⊤) :
    listGroup (s.defectRows l) = s.reduce.ker :=
  (s.defect_eq l hl).trans (QuotientGroup.ker_mk' _).symm

namespace Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

theorem image (l : ∀ i, List (s i).group) (top : ∀ i, listGroup (l i) = ⊤)
    (hl : PermList Γ (fun i => (l i).map (s i).act))
    (j : ∀ i, (s i).live) (hj : Num Γ (fun i => Roster.rank (s i).order (j i)))
    {b : α → ℕ} (hb : Num Γ b) (bound : ∀ i, Nat.card ((s i).lift (j i)) ≤ b i) :
    Fibre.Read Γ (fun i => (s i).task (j i)) :=
  Fibre.read _ (fun i => (s i).defectRows (l i)) (fun i => (s i).defect_kernel _ (top i))
    h.degree (h.finalRows j hj) (h.defect l hl) hb bound

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
