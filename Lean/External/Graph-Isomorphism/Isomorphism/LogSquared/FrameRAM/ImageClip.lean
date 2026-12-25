module

public import Isomorphism.LogSquared.FrameRAM.ImagePad

@[expose] public section

/-! # Project any visible ambient action by keeping only the complement and the passive part -/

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
variable {a : α → Node}

open GI.LogSquared.Positions
namespace Model
variable {v : Node}

def clip (B : Finset v.v.P.I) (g : v.Universe) : v.Universe :=
  (fun j => if j ∈ B then 1 else g.1 j,g.2)

theorem clip_eq (B : Finset v.v.P.I) (g : v.H) :
    clip B (v.v.q.incl g) =
      v.pad B (Discrepancy.outside v.labels v.passiveMap B g) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · by_cases h : j ∈ B <;> simp [clip,pad,h]; rfl
  change _ = (Passive.perm v.v.q.incl).toPerm g
  rw [Passive.perm,RightAction.toPerm_ofPerm]
  rfl

abbrev cropped (p : v.Model) (B : Finset v.v.P.I) (g : v.Universe) :=
  p.perm (clip (v := v) B g)

def Cuts (Γ : Formula.Context α) {a : α → Node} (p : ∀ i, (a i).Model)
    (l : ∀ i, List (a i).v.P.I) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ B : ∀ i, Finset (a (e i)).v.P.I, Mask Δ (a ∘ e) (fun i => l (e i)) B →
    ∀ g : ∀ i, (a (e i)).Universe, Scan.Table Δ (fun i => (p (e i)).perm (g i)) →
      Scan.Table Δ (fun i => (p (e i)).cropped (B i) (g i))

theorem Cuts.pull {p : ∀ i, (a i).Model} {l : ∀ i, List (a i).v.P.I}
    (h : Cuts Γ p l) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Cuts Δ (a := a ∘ e) (fun i => p (e i)) (fun i => l (e i)) := by
  intro γ Ω f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

end Model

end Node

end GI.LogSquared.FrameRAM
end
