module

public import Isomorphism.LogSquared.FrameRAM.StrataArchiveSubmit

@[expose] public section

/-! # Numbering both kinds of letters at all new active positions -/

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

structure Front (p r : ℕ) where
  I : Type
  [finite : Fintype I]
  [eqI : DecidableEq I]
  T : I → Type
  [group : ∀ i, Group (T i)]
  [eqT : ∀ i, DecidableEq (T i)]
  b : ∀ i, Piece (T i) p r
  sites : CoverTable I
  labels : ∀ i, CoverTable (b i).tag.pair.position
  vectors : ∀ i, CoverTable (b i).V
  forms : ∀ i, CoverTable (Module.Dual (b i).F (b i).V)
  names : ∀ i, CoverTable (b i).tag.pair.space
  tests : ∀ i, CoverTable (Module.Dual (b i).tag.pair.model.field (b i).tag.pair.space)

attribute [instance] Front.finite Front.eqI Front.group Front.eqT

namespace Front
variable {p r : ℕ} (a : Front p r)

abbrev A (i : a.I) : Type := (a.b i).tag.pair.position
abbrev inherited (j : a.I) : Local.Tables where
  space := { G := a.A j
             F := (a.b j).F
             V := (a.b j).V
             act := (a.b j).tag.ψ
             labels := a.labels j
             vectors := a.vectors j }
  forms := a.forms j

def order (n : ℕ) : RegularOrder a.A (Fin n) :=
  ⟨a.sites,a.labels,serial n⟩

abbrev active := ∑ i, (a.b i).width
abbrev score := ∑ i, (a.b i).weight
abbrev localAction := pairedActions (fun i => (a.b i).tag.pair)

end Front
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
