module

public import Isomorphism.LogSquared.FrameRAM.SweepResult
public import Isomorphism.LogSquared.FrameRAM.Dispatch

@[expose] public section

/-! # Close the panel recursion for a fixed rank bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential Support
variable {a : α → Node}

theorem Equipped.step (main : CFSG) (h : Equipped Γ a) (scale : Scale Γ a)
    (leaf : LeafSolver Γ a) (strict : StrictSolver Γ a) (down : Below Γ a) : Solved Γ a := by
  have all := h
  obtain ⟨l,ys,p,R,D,z,y,c,v,d,f⟩ := h
  have u : ContextData Γ a l p R D := ⟨c,v,d⟩
  apply z.dispatch
  · intro β Δ e inc _
    exact leaf inc (all.pull inc)
  intro β Δ e inc entry pos large
  exact entry.largeStep main (y.pull inc) (u.pull inc) (f.weaken inc)
    (scale.transport inc (fun _ => rfl)) large (Below.pull down inc) pos (strict.pull inc)

/-- The common bound here is external to the family. This induction does not
supply a uniform machine for ranks growing with the input. -/
theorem atScale {Q : α → Profile → Prop} (main : CFSG) (k : Ends Γ Q) (n : ℕ) :
    ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : β → Node, (∀ i, Q (e i) (v i).profile) → Equipped Δ v →
      Scale Δ v → (∀ i, (v i).v.P.rank ≤ n) → Solved Δ v := by
  induction n with
  | zero =>
    intro β Δ e inc v ok h ht bound
    obtain ⟨leaf,strict⟩ := k.localize inc v ok
    apply h.step main ht leaf strict
    intro γ Ω f j u _ drop _
    have no (i : γ) : False := Nat.not_lt_zero _ ((drop i).trans_le (bound (f i)))
    exact ⟨fun _ => none,Word.bit _ false,fun i => (no i).elim⟩
  | succ n ih =>
    intro β Δ e inc v ok h ht bound
    obtain ⟨leaf,strict⟩ := k.localize inc v ok
    apply h.step main ht leaf strict
    intro γ Ω f j u cut drop z
    have sub : Inclusion Γ Ω (e ∘ f) := ⟨j.port ∘ inc.port,fun y i =>
      (j.value (inc.port y) i).trans (inc.value y (f i))⟩
    exact ih sub u (fun i => k.drop _ _ _ (ok (f i)) (cut i)) z
      (ht.transport j (fun i => (cut i).limits))
      (fun i => Nat.le_of_lt_succ ((drop i).trans_le (bound _)))

theorem atRank {Q : α → Profile → Prop} (main : CFSG) (t : ℕ) (k : Ends Γ Q) (n : ℕ) :
    ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : β → Node, (∀ i, Q (e i) (v i).profile) → Equipped Δ v →
      (∀ i, (v i).z.t = t) → (∀ i, (v i).v.P.rank ≤ n) → Solved Δ v := by
  intro β Δ e inc v ok h ht
  exact atScale main k n inc v ok h (Or.inl ⟨t,ht⟩)

end Node

end GI.LogSquared.FrameRAM
end
