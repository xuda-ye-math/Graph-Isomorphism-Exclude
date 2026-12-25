module

public import Isomorphism.LogSquared.FrameRAM.LocalSiteImage
public import Isomorphism.LogSquared.FrameRAM.LocalAtomAccount

@[expose] public section

/-! # Recognized decomposition on an actual input projection -/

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
variable {r W u : ℕ} {v a : Node} {j : Trail v a}
namespace Inventory
variable (b : Inventory v.profile r W u) (i : v.v.P.I)
variable (main : CFSG) (cv : CoverFacts) (hr : highThreshold ≤ r)

def decompose : Decomposition where
  space := b.imageSpace i
  forms := b.forms i
  p := v.p
  r := r
  prime := v.prime
  field := b.charSlot i
  faithful := (b.graded i).τ.range.subtype_injective
  semisimple := Graded.faithful_semisimple _ (b.graded i)
  fit := b.widthSlot i
  factors := by
    let _ := v.prime
    let _ : CharP (b.localSpace i).F v.p := b.charSlot i
    exact (Detect.graded (F := (b.localSpace i).F) (V := (b.localSpace i).V)
      (projected (v.labels i) (b.front i).space.act) (b.widthSlot i) main cv (b.graded i) hr).some
end Inventory

variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}
variable {j : ∀ i, Fin (l i).length}

theorem Loaded.decompose (h : Loaded Γ l m t) (hj : Num Γ (fun i => (j i).val))
    (d : Data Γ v) (fund : Allowance Γ r W) (main : CFSG) (cv : CoverFacts)
    (hr : ∀ i, highThreshold ≤ r i) :
    Decomposition.Visible Γ
      (fun i => (t i).decompose ((l i).get (j i)) main cv (hr i)) W :=
  ⟨h.imageAt hj d fund,fund⟩
end Local

end Node

end GI.LogSquared.FrameRAM
end
