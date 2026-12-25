module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointChannels
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutComparisonContract
public import Isomorphism.LogSquared.FrameRAM.PlaneImages

@[expose] public section

/-! # The subgroup in the original action and its full image kernel -/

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
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed

structure Session where
  a : Junction
  G : Type
  [group : Group G]
  incl : G →* a.joint
  injective : Function.Injective incl
  seeds : Seeds G

attribute [instance] Session.group
namespace Session
variable (s : Session)

abbrev q := s.a.q
abbrev p := s.q.p
abbrev M := s.a.M
abbrev old := s.a.act.comp s.incl
abbrev f := s.a.next.comp s.incl
abbrev δ := s.a.extra.comp s.incl
abbrev image := s.q.play.comp s.f
theorem faithful : Function.Injective s.old := s.a.injective.comp s.injective
instance finite : Finite s.G := Finite.of_injective _ s.faithful
theorem layer : ImageLayer s.f s.δ s.p s.M := by
  let _ : Finite s.a.joint := Finite.of_injective _ s.a.injective
  exact s.a.inherited.restrict s.incl s.injective
theorem pos : 0 < s.M := ImageLayer.mass_pos s.f s.δ s.layer

def restrict (H : Subgroup s.G) (l : Seeds H) : Session :=
  ⟨s.a,H,s.incl.comp H.subtype,s.injective.comp H.subtype_injective,l⟩

variable {α : Type}
structure Read (Γ : Formula.Context α) (s : α → Session) : Prop where
  joint : Junction.Read Γ (fun i => (s i).a)
  seeds : PermList Γ (fun i => (s i).seeds.entries.map (s i).old)
  size : ∃ L, Num Γ L ∧ ∀ i, (s i).M ≤ L i

end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
