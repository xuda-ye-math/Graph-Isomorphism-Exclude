module

public import Isomorphism.LogSquared.FrameRAM.SummandCutPair

@[expose] public section

/-! # Keep each paired position attached to its incoming coordinate and two displayed groups -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead

structure Slot where
  s : Division
  j : s.live
  main : CFSG
  c : CoverFacts
  cp : s.v.v.P.inPrime s.v.p

namespace Slot
variable (u : Slot)

abbrev image := u.s.task u.j
abbrev plan := u.s.plan
abbrev D := u.s.pair u.main u.c u.cp u.j
abbrev model := u.s.model u.main u.c u.cp u.j
abbrev deck := u.plan.deck u.j.val
abbrev pick : Models.Answer u.deck.rows.length := u.s.pick u.j

theorem hit : Models.scan u.deck.rows = some u.pick :=
  (picked (pickedModel_spec u.s.P u.s.table 512 u.j)).2

theorem correct : Models.Ready u.deck.all u.pick := u.s.verified u.main u.c u.j

structure Read (Γ : Formula.Context α) (u : α → Slot) : Prop where
  full : Fibre.Read Γ (fun i => (u i).image)
  simple : Access Γ (fun i => (u i).plan) (fun i => (u i).j.val)

namespace Read
variable {u : α → Slot} (h : Read Γ u)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Read Δ (fun i => u (e i)) :=
  ⟨h.full.pull inc,h.simple.weaker inc⟩

theorem extend (n : α → ℕ) : Read (Γ.bindFin n) (fun z => u z.1) :=
  ⟨h.full.extend n,h.simple.extend n⟩

theorem ready : MatchPlay.Ready Γ (fun i => (u i).deck) := h.simple.ready
theorem data : ModelPlay.Given Γ (fun i => (u i).pick.1.val) :=
  ModelPlay.parse (MatchPlay.chosen_parameter (y := fun i => (u i).pick) h.ready
    (fun i => (u i).hit))

end Read
end Slot

namespace Division.Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

theorem slot (c : CoverFacts) (facts : PolarFacts)
    (cp : ∀ i, (s i).v.v.P.inPrime (s i).v.p)
    (l : ∀ i, List (s i).group) (top : ∀ i, listGroup (l i) = ⊤)
    (hl : PermList Γ (fun i => (l i).map (s i).act)) (j : ∀ i, (s i).live)
    (hj : Num Γ (fun i => Roster.rank (s i).order (j i))) :
    Slot.Read Γ (fun i => ⟨s i,j i,main,c,cp i⟩) := by
  have ha := h.access (fun i => (j i).val) (h.original j hj)
  exact ⟨h.image l top hl j hj (Cap.fixed_power ha.count 65)
    (fun i => (s i).budget main c (cp i) facts _),ha⟩
end Division.Read

end Summand

end Node

end GI.LogSquared.FrameRAM
end
