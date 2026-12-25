module

public import Isomorphism.LogSquared.AffineRAM.Walk

@[expose] public section

/-! # Bounded replay of the full positive-dimensional affine computation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
namespace Split
variable (E : Simple K j)
variable (x : Positive j)

def positive (u : Source x) : Answer x.toProblem :=
  let r := descend E x u
  ⟨r.answer,r.log⟩

theorem price (u : Source x) :
    Budget K E.l E.a (E.b + 6) x.d x.N (positive E x u).log := by
  let r := descend E x u
  refine ⟨r.budget.trans ?_,r.events⟩
  have h : x.M.dimension ≤ LogSquaredBudget 0 6 x.N x.d := by
    rw [LogSquaredBudget,Nat.zero_mul,pow_zero,one_mul]
    exact x.M.dimension_le_width.trans (x.h.width.trans
      (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
  rw [Nat.mul_comm]
  exact LogSquaredBudget.product (le_refl (fee E x)) h

theorem run {x : α → Positive j}
    (u : ∀ i, Source (x i)) (h : Inputs Γ (fun i => (x i).toProblem)) :
    Plays Γ (fun i => (positive E (x i) (u i)).log)
      (fun i => (positive E (x i) (u i)).output) := by
  let r := fun i => descend E (x i) (u i)
  obtain ⟨hn,a⟩ := Problem.read (fun i => (x i).toProblem) h.payload
  have space : Num Γ (fun i => room (x i)) :=
    Cap.fixed_power ((h.degree.add hn).add (Num.const _ 2)) 193
  have count := (Num.const Γ 2).mul a.dimension
  exact Stack.replay (uniform E h.degree h.scale) h.payload space count
    (n := fun i => (r i).visits) (fun i => (Nat.le_succ _).trans (r i).count)
    (fun i => (r i).replay)

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
