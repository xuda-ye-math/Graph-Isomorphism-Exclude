module

public import Isomorphism.LogSquared.FrameRAM.LocalSiteRange
public import GIReduce.LogSquared.Positions.TreeDualSlotData

@[expose] public section

/-! # A computed semisimplification for the true projection at every site -/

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
open DualAxis GI.Service
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}
variable {j : ∀ i, Fin (l i).length}

namespace Inventory
section
variable {s : Profile} {r W u : ℕ} (b : Inventory s r W u) (i : s.P.I)

theorem charSlot : CharP (b.front i).space.F s.p := (b.recd.atlas.slots i).characteristic
theorem widthSlot : (b.front i).space.width ≤ r := (b.recd.atlas.slots i).width

end

variable {v : Node} {r W u : ℕ} (b : Inventory v.profile r W u) (i : v.v.P.I)

def graded : Graded (DualAxis.projected (v.labels i) ((b.front i).space.act)) v.p :=
  let _ : CharP (b.localSpace i).F v.p := b.charSlot i
  (b.localSpace i).graded (b.forms i) v.p

def gradedSpace := (b.localSpace i).vary (b.graded i).τ

end Inventory

theorem Loaded.gradedAt (h : Loaded Γ l m t) (hj : Num Γ (fun i => (j i).val))
    (d : Data Γ v) (fund : Allowance Γ r W) :
    Paired Γ (a := fun i => (t i).gradedSpace ((l i).get (j i)))
      (fun i => (t i).forms ((l i).get (j i))) := by
  let k := fun i => (l i).get (j i)
  let _ : ∀ i, Fact (v i).p.Prime := fun i => (v i).prime
  let _ : ∀ i, CharP ((t i).localSpace (k i)).F (v i).p :=
    fun i => (t i).charSlot (k i)
  exact (h.projectedChart hj d).graded (p := fun i => (v i).p) fund
    (fun i => (t i).widthSlot (k i))
end Local

end Node

end GI.LogSquared.FrameRAM
end
