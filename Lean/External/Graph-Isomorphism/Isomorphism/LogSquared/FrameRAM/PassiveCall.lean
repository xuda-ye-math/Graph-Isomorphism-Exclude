module

public import Isomorphism.LogSquared.FrameRAM.PassivePay

@[expose] public section

/-! # Expose one change of product independently of the number of remaining trees -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions GI.LogSquared.Models
variable {t W B : α → ℕ} {j n : ℕ}

/-- At the eighth arrival only the action and the tests for the active
kernel are needed. Earlier arrivals start another full frame scan. -/
def Delivered (Γ : Formula.Context α) (a : α → Node) (j n : ℕ) : Prop :=
  if j = 8 then Data Γ a ∧ Tests Γ a (fun i => (a i).residual)
  else Equipped Γ a ∧ (∀ i, (a i).v.P.rank ≤ n)

def Rebuild (Γ : Formula.Context α) (t W B : α → ℕ) (n : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ℕ), j < 8 → ∀ a : β → Node, Equipped Δ a →
      (∀ i, Budgeted (t (e i)) (W (e i)) (B (e i)) j (a i).profile) →
      (∀ i, 0 < (a i).v.d) → (∀ i, (a i).z.M < (a i).v.active) →
      (∀ i, (a i).StrictInput) →
      (∀ i, ∃ r, Nonempty (SwitchAt (a i) (t (e i)) r)) →
      (∀ {γ : Type} {Ω : Formula.Context γ} {u : γ → β}, Inclusion Δ Ω u →
        ∀ v : γ → Node, (∀ i, Arrival (a (u i)) (v i) (t (e (u i)))) →
          Delivered Ω v (j+1) n → Solved Ω v) → Solved Δ a

theorem close_eighth (main : CFSG) {a v : α → Node} {b : α → ℕ}
    (hq : ∀ i, Budgeted (t i) (W i) (B i) j (a i).profile)
    (hj : j+1 = 8) (gap : ∀ i, (a i).StrictInput)
    (d : ∀ i, Arrival (a i) (v i) (t i)) (u : Delivered Γ v (j+1) n)
    (lease : Num Γ b) (reserve : ∀ i, 2^W i ≤ b i) : Solved Γ v := by
  rw [Delivered,ite_eq_left hj] at u
  apply u.1.lastImage _ u.2 lease reserve
  · intro i
    rw [(d i).exact_profile]
    exact (hq i).toRound.last _ _ _ _ (gap i) main hj
  intro i
  exact ((hq i).next main (gap i) (d i)).solvable

end Node

end GI.LogSquared.FrameRAM
end
