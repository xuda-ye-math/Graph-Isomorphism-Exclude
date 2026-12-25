module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutFront

@[expose] public section

/-! # The passive image uses only its supported positions and one fixed point -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout

structure Rear (p r : ℕ) where
  O : Type
  [finite : Fintype O]
  B : O → PassiveFactor p r
  P : Type
  [group : Group P]
  Z : Type
  single : Unique Z
  D : PassiveData P Z B
  sites : CoverTable (Supported B)
  labels : ∀ i : Supported B, CoverTable (B i.val).G
  vectors : ∀ i : Supported B, CoverTable (B i.val).V
  forms : ∀ i : Supported B, CoverTable (Module.Dual (B i.val).F (B i.val).V)

attribute [instance] Rear.finite Rear.group

namespace Rear
variable {p r : ℕ} (s : Rear p r)
abbrev J := Supported s.B
abbrev U (j : s.J) := (s.B j.val).G
abbrev width := ∑ j, passiveWidth (s.B j)

abbrev atSite (j : s.J) : Local.Tables where
  space := { G := s.U j
             F := (s.B j.val).F
             V := (s.B j.val).V
             act := (s.B j.val).ρ
             labels := s.labels j
             vectors := s.vectors j }
  forms := s.forms j

abbrev pool := s.sites.rows.map s.atSite

def order : RegularOrder s.U Unit :=
  ⟨s.sites,s.labels,⟨[()],fun _ => by simp,List.nodup_singleton _⟩⟩

def place : s.P →* Full s.U Unit :=
  ((MonoidHom.fst _ _).comp (terminalMap s.D)).prod 1

theorem injective : Function.Injective s.place := by
  let _ := s.single
  intro x y h
  have e := congrArg Prod.fst h
  exact terminal_injective s.D (Prod.ext e (Subsingleton.elim _ _))

def act := s.order.action.comp s.place

theorem faithful : Function.Injective s.act :=
  s.order.faithful.comp s.injective

end Rear
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
