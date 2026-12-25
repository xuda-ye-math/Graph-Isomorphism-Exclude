module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossVisible

@[expose] public section

/-! # Testing the simultaneous inner preimage on all displayed positions -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
variable {z : α → Cross}
namespace Visible
variable (h : Visible Γ z)
include h

theorem inner {j : ∀ i, (z i).I} (hj : Num Γ (fun i => Roster.rank (z i).sites (j i)))
    (x : ∀ i, (z i).v.H) (hx : Scan.Table Γ (fun i => (z i).v.act (x i))) :
    Num Γ (fun i => bit ((z i).projection (j i) (x i) ∈ ((z i).site (j i)).K)) := by
  have hn : ∀ i, ((z i).localAt (j i)).E.Normal := fun i =>
    inferInstanceAs ((z i).localAt (j i)).k.E.Normal
  exact @Member.innerTest α Γ _ (fun i => (z i).projection (j i) (x i)) _ _ hn
    (h.parts hj).high (h.parts hj).initial (fun i => ((z i).localAt (j i)).direct)
    (h.projected hj x hx)

theorem gateTest : Tests Γ (fun i => (z i).v) (fun i => (z i).group) := by
  intro β Δ e k x hx
  let n := fun i => (z (e i)).sites.rows.length
  apply (every (fun i => (z (e i)).sites) (h.entry.count.weaken k)
    (fun i j => (z (e i)).projection j (x i) ∈ ((z (e i)).site j).K)
      (((h.pull k).lift n).inner (j := fun y => (z (e y.1)).sites.rows.get y.2)
        (numbered _) (fun y => x y.1) (hx.liftFin n))).congr
  intro i
  exact congrArg bit (propext (gate_iff (z (e i)).site (z (e i)).projection (x i)).symm)

end Visible
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
