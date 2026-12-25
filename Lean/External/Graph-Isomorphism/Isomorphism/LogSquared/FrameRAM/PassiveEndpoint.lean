module

public import Isomorphism.LogSquared.FrameRAM.PassiveBranch

@[expose] public section

/-! # Localize a non-solvable leaf to the positive passive factors of the same comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open Profile.Layout DualAxis
variable {r W u : α → ℕ}

def SmallService (Γ : Formula.Context α) (r W u : α → ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (v : β → Node)
      (x : ∀ i, (v i).profile.Record (r (e i)) (W (e i)) (u (e i)))
      (p : ∀ i, Profile.Layout (x i)) (m : ∀ i, (v i).Model)
      (R : ∀ i, Model.Room (m i)) (hr : ∀ i, 0 < r (e i))
      (h : ∀ i, (v i).Unmarked),
      Model.Ready Δ (p := m) R →
      (∀ i, Subsingleton (x i).Z) →
      Prepared Δ (nodes p m hr h) →
      Intersections Δ (a := nodes p m hr h) (fun i => (R i).meets) →
      Solved Δ (nodes p m hr h)

theorem SmallService.leaf (f : SmallService Γ r W u) (hr : ∀ i, 0 < r i)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (v : β → Node) (family : ∀ i, (v i).profile.Single (r (e i)) (W (e i)) (u (e i)))
    (w : Equipped Δ v) (small : ∀ i, (v i).v.active ≤ (v i).z.M) :
    Solved Δ v := by
  apply w.smallCase small
  intro γ Ω j t b hb sub _ zero
  have s : Inclusion Γ Ω (e ∘ j) :=
    ⟨t.port ∘ inc.port,fun k i => (t.value (inc.port k) i).trans (inc.value k (j i))⟩
  exact hb.terminalBranch (fun i => hr (e (j i))) (fun i => (sub i).single (family (j i)))
    zero (fun x p m R => f s b x p m R (fun i => hr (e (j i))) zero)

end Node

end GI.LogSquared.FrameRAM
end
