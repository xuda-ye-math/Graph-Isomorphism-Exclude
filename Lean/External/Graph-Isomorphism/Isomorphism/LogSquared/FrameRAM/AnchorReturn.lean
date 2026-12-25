module

public import Isomorphism.LogSquared.FrameRAM.AnchorEquipped
public import Isomorphism.LogSquared.FrameRAM.LayerMeasure
public import Isomorphism.LogSquared.FrameRAM.RadicalVisit

@[expose] public section

/-! # A full layer answer from recursion only on the complementary panel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

open Blocks Blocks.Sections
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue

namespace Anchor
variable {p : b.node.Model} (r : Anchor x p)

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} {r : ∀ i, Anchor (x i) (p i)}
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

def Down (Γ : Formula.Context α) {b : α → Sheet} (x : ∀ i, (b i).Mark)
    (p : ∀ i, (b i).node.Model) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : β → Node, (∀ i, ∃ c : Descent (x (e i)), a i = c.child (p (e i))) →
      Equipped Δ a → Solved Δ a

set_option maxHeartbeats 410000 in
theorem layerReply (h : ContextReady Γ x p) (a : Given r Γ)
    (f : Bands.Frame Γ (fun i => (r i).z.d) (fun i => (r i).host))
    (down : Down Γ x p) :
    ∃ z : ∀ i, RadicalPass.Charge (r i).layer (r i).bound,
      Word Γ (fun i => Solvable.reply (r i).host.act (z i).result.answer) := by
  have inc : Inclusion Γ (Γ.bindFin (count r)) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have op : Equipped (Γ.bindFin (count r)) (children r) → Solved (Γ.bindFin (count r)) (children r) := by
    apply down inc (children r)
    intro t
    exact ⟨_,((r t.1).child ((r t.1).z.requests.get t.2)).symm⟩
  obtain ⟨y,w⟩ := solve r h a op
  let saved := fun i => Solvable.reply (r i).host.act (y i).answer
  let Δ := Γ.adjoin saved
  have keep : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  have final : Bands.Delivered Δ (fun i => (r i).layer) (fun i => (r i).host) := by
    apply (f.pull keep).finish y (Word.input Δ none)
    intro β e c hc _ v
    have j : Inclusion Γ (Δ.reindex e) e := ⟨some,fun _ _ => rfl⟩
    exact down j (fun i => ((r (e i)).affine (c i) (hc i)).node)
      (fun i => ⟨_,((r (e i)).linear_child (c i) (hc i)).symm⟩)
      (difference (r := fun i => r (e i)) (c := c) hc (h.pull j) v)
  obtain ⟨result,read⟩ := final
  exact ⟨fun i => ⟨result i,(r i).z.visits (r i).host (y i),
    ((r i).z.visit_price (r i).host (y i)).1,((r i).z.visit_price (r i).host (y i)).2⟩,
    w.letWord read⟩

end Anchor

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
