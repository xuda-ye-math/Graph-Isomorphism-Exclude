module

public import Isomorphism.LogSquared.CompactRAM.Zero

@[expose] public section

/-! # Raw leaves use the same residual policy for every zero-threshold solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CompactPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build (cover wire view)
open GI.Vector.Affine (Principal)
open GI.LogSquared.Feedback

open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k : ℕ}

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)

theorem wide {d : ℕ} {j : Internal d} {F : GI.Faithful.Ordinary.Frame j}
    {hd : 5 ≤ d} (q : Item F hd) : ¬ Equations.Fits q 0 :=
  fun h => q.task.leaf.wide.not_ge h

variable (d : ℕ) (A : Job.Link.Solver 0) (R : Job.Link.Residual 0)

def policy : Bilateral.AffineSpec := fun u q a s =>
  u.d = d ∧ match (Equations.screen q).out with
    | .inl z => a = z.answer ∧ s = []
    | .inr z => R u q (Equations.request q ⟨wide q,z.2.down⟩ z.1) a s

theorem same : Job.Link.policy d A R = policy d R := by
  funext u q a s
  unfold Job.Link.policy policy
  rw [dite_eq_right (wide q)]
  cases (Equations.screen q).out <;> rfl

theorem family {δ : α → ℕ} {S : α → Job.Link.Residual 0} :
    Job.Link.family δ A S = fun i => justAffine (δ i) (policy (δ i) (S i)) := by
  funext i
  rw [Job.Link.family,same]

end GI.LogSquared.Wide.Wire.CompactPlay
end
