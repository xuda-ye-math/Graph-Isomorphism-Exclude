module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCommuting

@[expose] public section

/-! # Commutation survives quotient, restriction and the final coset -/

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
open GI.FiniteAlgebra Module
namespace Ordinary

variable {s : Session} (t : Ordinary s)

variable {u : t.d.Flat} (hu : t.Stable u) (h : t.Commuting)
include h

theorem commute_above : (t.above u hu).Commuting := by
  have down (g : s.G) (x : t.d.V) :
      (t.above u hu).ρ.act g (u.U.mkQ x) = u.U.mkQ (t.ρ.act g x) :=
    t.cover.down_mk hu g x
  constructor
  · intro k hk
    obtain ⟨c,hc⟩ := h.reduced k hk
    refine ⟨c,?_⟩
    intro v
    obtain ⟨x,rfl⟩ := u.U.mkQ_surjective v
    exact (down k x).trans ((congrArg u.U.mkQ (hc x)).trans (map_smul _ _ _))
  intro g k hk v
  obtain ⟨x,rfl⟩ := u.U.mkQ_surjective v
  rw [down,down,down,down,h.exact_lifts g k hk]

theorem commute_below : (t.below u hu).Commuting := by
  constructor
  · intro k hk
    obtain ⟨c,hc⟩ := h.reduced k hk
    exact ⟨c,fun v => Subtype.ext (hc v.val)⟩
  exact fun g k hk v => Subtype.ext (h.exact_lifts g k hk v.val)

theorem commute_factor (j : ℕ) : (t.factor j).Commuting :=
  (t.stage j).commute_below _ (t.commute_above _ h)

theorem commute_after (c : GeneratorCoset s.G) : (t.after c).Commuting :=
  ⟨fun x hx => h.reduced x.val hx,fun g x hx => h.exact_lifts g.val x.val hx⟩

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
