module

public import Isomorphism.LogSquared.FrameRAM.DescentRoom
public import Isomorphism.LogSquared.FrameRAM.DescentMask

@[expose] public section

/-! # Inherit arbitrary cuts on the surviving positions -/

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

namespace Descent
variable (c : Descent x) {p : b.node.Model}

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} (c : ∀ i, Descent (x i))
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

theorem cuts (h : Entry Γ (fun i => (b i).node) l)
    (m : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (hc : Model.Cuts Γ p l) :
    Model.Cuts Γ (a := fun i => (c i).child (p i)) (fun i => (c i).model (p i))
      (fun i => positions (b := b i) (l i)) := by
  intro β Δ e inc C u g hg
  have mm : Mask Δ (fun i => (b (e i)).node) (fun i => l (e i)) (fun i => (b (e i)).B) := by
    intro γ Ω f j
    exact m (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
      (j.value (inc.port k) z).trans (inc.value k (f z))⟩
  have r : Mask Δ (fun i => (b (e i)).node) (fun i => l (e i))
      (fun i => expand (b := b (e i)) (C i)) := mask (b := b ∘ e) (p := fun i => p (e i)) (l := fun i => l (e i))
    (x := fun i => x (e i)) (fun i => c (e i)) (h.pull inc) mm C u
  apply Word.congr (hc inc (fun i => expand (b := b (e i)) (C i)) r
    (fun i => (b (e i)).node.pad (b (e i)).B (g i)) hg)
  intro i
  exact congrArg (fun z => (Codec.permutation _).put ((p (e i)).perm z))
    ((c (e i)).pad_clip (p := p (e i)) (C i) (g i)).symm

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
