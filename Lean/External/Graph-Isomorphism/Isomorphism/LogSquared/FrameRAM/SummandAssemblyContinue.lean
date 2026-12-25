module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyEndpoint
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyFund

@[expose] public section

/-! # Run the eighth comparison without another recursive panel -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower
def Continue (Γ : Formula.Context α) (t W B r : α → ℕ) (j : ℕ) : Prop :=
  j+1 ≠ 8 →
    ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ v : β → Node,
        (∀ i, Meter (t (e i)) (W (e i)) (B (e i)) (j+1) (nextRadius (r (e i))) (v i).profile) →
        Equipped Δ v → Funded Δ v → Solved Δ v

variable {d : α → Scene} {W B r b : α → ℕ} {j : ℕ}

theorem deliver (h : Read Γ (fun i => (d i).a))
    (m : ∀ i, Meter (d i).t (W i) (B i) j (r i) (d i).src.profile)
    (ht : Num Γ (fun i => (d i).t)) (hr : Num Γ r)
    (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i) (width : ∀ i, W i ≤ B i)
    (next : Continue Γ (fun i => (d i).t) W B r j) :
    Endpoints Γ (fun i => (d i).route) := by
  intro β Δ e inc x hx z u
  let s := fun i => Piece.stop (d := d (e i)) (x i) (hx i)
  have k := Stop.resume (s := s) (W := W ∘ e) (B := B ∘ e) (r := r ∘ e)
    (j := j) (b := b ∘ e) (h.pull inc) z (fun i => m (e i))
    (lease.weaken inc) (fun i => pay (e i)) (fun i => width (e i))
    (ht.weaken inc) (hr.weaken inc) u
  apply k
  intro hj p a
  exact next hj inc (fun i => (s i).child) p a
    (Stop.funded (s := s) (W := W ∘ e) (B := B ∘ e) (r := r ∘ e)
      (j := j) (b := b ∘ e) (fun i => m (e i)) (lease.weaken inc) (fun i => pay (e i)) a)
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
