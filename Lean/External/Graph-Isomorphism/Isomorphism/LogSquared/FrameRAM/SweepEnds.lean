module

public import Isomorphism.LogSquared.FrameRAM.ProfileBound
public import Isomorphism.LogSquared.FrameRAM.CoreClose
public import Isomorphism.LogSquared.FrameRAM.Equipped
public import Isomorphism.LogSquared.FrameRAM.Dispatch

@[expose] public section

/-! # Distinguish small panels from strict residual subgroups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
variable {a : α → Node}

def StrictSolver (Γ : Formula.Context α) (a : α → Node) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : β → Node, Equipped Δ v →
      (∀ i, (a (e i)).profile.Restricts (v i).profile) →
      (∀ i, (v i).v.d = (a (e i)).v.d) →
      (∀ i, 0 < (v i).v.d) → (∀ i, (v i).z.M < (v i).v.active) →
      (∀ i, (v i).StrictInput) → Solved Δ v

theorem StrictSolver.pull (h : StrictSolver Γ a) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : StrictSolver Δ (a ∘ e) := by
  intro γ Ω f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

def LeafSolver (Γ : Formula.Context α) (a : α → Node) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    Equipped Δ (a ∘ e) → (∀ i, 0 < (a (e i)).v.d) →
      (∀ i, (a (e i)).v.active ≤ (a (e i)).z.M) → Solved Δ (a ∘ e)

theorem solvableLeaf (passive : ∀ i, Group.IsSolvable (a i).passiveImage) : LeafSolver Γ a := by
  rintro β Δ e inc ⟨l,_,_,_,_,v,_⟩ _ small
  exact v.toData.terminal (fun i => passive (e i)) v.toSites.test small v.cap (fun _ => le_rfl)

/-- The two boundary solvers receive only profiles reachable within their
uniform family. Smaller panels inherit the same family index. -/
structure Ends (Γ : Formula.Context α) (Q : α → Profile → Prop) : Prop where
  narrow : ∀ i s w, Q i s → s.Restricts w → Q i w
  drop : ∀ i s w, Q i s → s.Deletes w → Q i w
  leaf : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : β → Node, (∀ i, Q (e i) (v i).profile) → Equipped Δ v →
      (∀ i, 0 < (v i).v.d) → (∀ i, (v i).v.active ≤ (v i).z.M) → Solved Δ v
  gap : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : β → Node, (∀ i, Q (e i) (v i).profile) → Equipped Δ v →
      (∀ i, 0 < (v i).v.d) → (∀ i, (v i).z.M < (v i).v.active) →
      (∀ i, (v i).StrictInput) → Solved Δ v

variable {Q : α → Profile → Prop}

theorem Ends.localize (k : Ends Γ Q) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) (v : β → Node)
    (ok : ∀ i, Q (e i) (v i).profile) : LeafSolver Δ v ∧ StrictSolver Δ v := by
  constructor
  · intro γ Ω f j
    exact k.leaf (e := e ∘ f) ⟨j.port ∘ inc.port,fun z i =>
      (j.value (inc.port z) i).trans (inc.value z (f i))⟩ (v ∘ f) (fun i => ok _)
  intro γ Ω f j w h sub _
  exact k.gap (e := e ∘ f) ⟨j.port ∘ inc.port,fun z i =>
    (j.value (inc.port z) i).trans (inc.value z (f i))⟩ w
    (fun i => k.narrow _ _ _ (ok (f i)) (sub i)) h

end Node

end GI.LogSquared.FrameRAM
end
