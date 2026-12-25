module

public import Isomorphism.LogSquared.FrameRAM.CascadeBill
public import Isomorphism.LogSquared.FrameRAM.CascadeBind

@[expose] public section

/-! # Root-relative eligibility for a batch of recursive questions -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

def Bridge (Γ : Formula.Context α) (r : α → Root) (b : α → Sheet)
    (p : ∀ i, (b i).node.Model) : Prop :=
  Visible Γ r ∧ ∃ j : ∀ i, Trail (r i).a (b i).node,
    (∀ i, Fits (r i) (b i).node (j i) (p i)) ∧
    Trail.Indexed Γ (fun i => (r i).L) j ∧
    Mask Γ (fun i => (b i).node) (fun i => (j i).rows (r i).L) (fun i => (b i).B)

variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}

theorem Bridge.pull (h : Bridge Γ r b p) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Bridge Δ (r ∘ e) (b ∘ e) (fun i => p (e i)) := by
  obtain ⟨d,j,v,t,m⟩ := h
  refine ⟨d.pull inc,fun i => j (e i),fun i => v (e i),t.pull inc,?_⟩
  intro γ Ω f k
  exact m (e := e ∘ f) ⟨k.port ∘ inc.port,fun q y =>
    (k.value (inc.port q) y).trans (inc.value q (f y))⟩

variable {x : ∀ i, (b i).Mark} (c : ∀ i, Sheet.Descent (x i))
    {j : ∀ i, Trail (r i).a (b i).node}

theorem nextMask (u : Trail.Indexed Γ (fun i => (r i).L) j)
    (h : Mask Γ (fun i => (b i).node) (fun i => (j i).rows (r i).L) (fun i => (b i).B)) :
    Trail.Indexed Γ (fun i => (r i).L)
      (fun i => (j i).trans (Trail.edge (c i) (p i))) := by
  refine ⟨u.toBase,?_⟩
  intro β Δ e inc k w
  have a := u.mask inc k w
  have d := u.expand (fun i => (b i).B) h inc k w
  apply (bit_not (bit_and (bit_not a) (bit_not d))).congr
  intro i
  have he : ((j (e i)).trans (Trail.edge (c (e i)) (p (e i)))).omitSet =
      (j (e i)).omitSet ∪ (b (e i)).B.image (j (e i)).site := by
    exact (Trail.deleted_trans (j (e i)) (Trail.edge (c (e i)) (p (e i)))).trans
      (congrArg (fun A => (j (e i)).omitSet ∪ A.image (j (e i)).site)
        (Trail.dropped (c (e i)) (p (e i))))
  simp only [he,Finset.mem_union,← not_or,not_not]
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
