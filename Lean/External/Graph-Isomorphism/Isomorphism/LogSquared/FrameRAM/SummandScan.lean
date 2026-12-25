module

public import Isomorphism.LogSquared.FrameRAM.SummandRepresentatives

@[expose] public section

/-! # Capped enumeration in each simple projection on the original action domain -/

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
namespace Inputs
open GI.RAM.First.Affine.Chart
variable {p : α → Plan} {main : CFSG} (h : Inputs Γ main p)
variable {c : α → ℕ} (hc : Num Γ c)
    {k : ∀ i, Fin (p i).length} (hk : Num Γ (fun i => (k i).val))
    (bound : ∀ i, Nat.card ((p i).T ((p i).index (k i))) ≤ c i)

include h hk in
theorem matchesAt : Seed.Matches Γ
    (fun i => (p i).regular ((p i).index (k i))) (fun _ => 1) (fun i => (p i).v.act) := by
  let _ := Clock.short main
  intro β Δ e port hp x y hx hy
  have hn := h.degree.pull e port hp
  have test := PermList.member (Word.pull (kernel h hk) e port hp) (hx.mul (hy.inv hn) hn) hn
  exact test.congr fun z => congrArg bit (propext ((p (e z)).compares (k (e z)) (x z) (y z)))

include h hk bound hc in
theorem scan : PermList Γ (fun i =>
    ((p i).lifts ((p i).index (k i))).map (p i).v.act) := by
  let _ := Clock.short main
  have ht := Seed.stages (fun i => (p i).regular ((p i).index (k i))) (fun _ => 1)
    (fun i => (p i).v.act) (fun i => (p i).s) h.degree hc h.roots
    (fun i => by rw [Plan.saturates _ _ (bound i),Plan.card]; exact bound i) (matchesAt h hk)
  apply Word.congr ht
  intro i
  dsimp only
  rw [Plan.saturates _ _ (bound i)]

end Inputs

end Summand

end Node

end GI.LogSquared.FrameRAM
end
