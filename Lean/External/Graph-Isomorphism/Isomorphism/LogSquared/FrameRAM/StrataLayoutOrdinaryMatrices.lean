module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySectionRead

@[expose] public section

/-! # Recover the prime matrix of a group element by applying it to the displayed axes -/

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

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

abbrev matrixAt {s : Session} (t : Ordinary s) (g : s.G) :=
  (t.ρ.act g).toLinearMap.restrictScalars (ZMod s.p)

theorem Read.linear (h : Read Γ d) (g : ∀ i, (s i).G)
    (hg : Scan.Table Γ (fun i => (s i).old (g i))) :
    BasisRAM.Map Γ (fun i => (d i).d.c) (fun i => (d i).d.c)
      (fun i => (d i).matrixAt (g i)) := by
  have b := h.left.base
  let n := fun i => (d i).d.n
  refine ⟨b,b,b.collect _ _ ?_⟩
  have j : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact h.move j (fun z => g z.1) (fun z => (d z.1).d.c z.2) (hg.liftFin n)
    ((b.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
