module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualExhibit

@[expose] public section

/-! # The leaf of a priced traversal is an ordinary local computation -/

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

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.Service Support
variable {g : α → Control} {f : α → Policy}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}

  {d : stock g a}


theorem Retained.pull (h : Retained Γ g a j p d)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Retained Δ (g ∘ e) (a ∘ e) (fun i => j (e i)) (fun i => p (e i)) (fun i => d (e i)) :=
  ⟨h.toPrepared.pull inc,h.funds.pull inc,h.access.pull inc,fun i => h.price (e i)⟩

theorem Retained.leaf (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (h : Retained Γ g a j p d) (small : ∀ i, (a i).v.active ≤ (a i).z.M) : Solved Γ a :=
  Local.Loaded.leaf main cv pol h.access h.funds h.toPrepared.equipped small

def Change (Γ : Formula.Context α) (g : α → Control) :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ {v : β → Node} {k : ∀ i, Trail (g (e i)).root.a (v i)} {m : ∀ i, (v i).Model}
      {s : stock (g ∘ e) v}, Retained Δ (g ∘ e) v k m s →
        (∀ i, (v i).z.M < (v i).v.active) → (∀ i, (v i).StrictInput) →
          ∀ h : β → Policy, Settled Δ (g ∘ e) v h

theorem Exhibit.boundary (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    {t : stock g (fun i => (g i).root.a)} (h : Exhibit Γ g t)
    (strict : Change Γ g) : Boundary Γ g := by
  refine ⟨h.header,?_,?_⟩
  · intro β Δ e inc v k m u small
    obtain ⟨_,l⟩ := (h.pull inc).retain u
    exact l.leaf main cv pol small
  intro β Δ e inc v k m u big gap f
  obtain ⟨_,l⟩ := (h.pull inc).retain u
  exact strict inc l big gap f
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
