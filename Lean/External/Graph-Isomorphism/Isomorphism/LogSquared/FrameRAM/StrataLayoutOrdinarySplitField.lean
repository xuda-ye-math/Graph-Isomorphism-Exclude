module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryRoots

@[expose] public section

/-! # Every extended kernel lift satisfies a common split relation -/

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

theorem split_field (r : t.Live) (h : t.Central) :
    (t.extend (t.extension r h)).Splitting := by
  let e := t.extension r h
  let _ : Fintype e.E := Fintype.ofFinite _
  change ∃ n, SplitAction (extendAction t.ρ e.E) s.f n
  refine ⟨Fintype.card e.E - 1,Nat.sub_pos_of_lt Fintype.one_lt_card,
    fun g k hk => extend_exact t.ρ e.E (h.exact_lifts g k hk),?_⟩
  intro k hk
  refine ⟨1,1,?_,all_roots e.E⟩
  have p := extend_power t.ρ (n := Fintype.card e.E - 1) e.E (g := k) (c := 1)
    ((t.power_one r h k hk).trans (one_smul _ _).symm)
  simpa only [Units.val_one,map_one,one_smul] using p

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
