module

public import Isomorphism.LogSquared.FrameRAM.RadicalLimit

@[expose] public section

/-! # Specialize a family of adaptive passes to the observed comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace RadicalPass.Route
variable {a : α → Job} {b : α → ℕ} (f : ∀ i, Route (a i) (b i))

abbrev one {q : Job} {d : ℕ} (v : Route q d) : ∀ _ : Unit, Route q d := fun _ => v

theorem reached_one (i : α) (j : ℕ) (h : j ≤ (a i).limit) :
    reached (a := fun _ => a i) (b := fun _ => b i) (one (f i)) () j h =
      reached f i j h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg (next f i ⟨j,h⟩) (ih (Nat.le_of_succ_le h))

theorem last_one (i : α) :
    last (a := fun _ => a i) (b := fun _ => b i) (one (f i)) () = last f i := by
  unfold last
  rw [reached_one]

theorem dims_one (i : α) :
    dims (a := fun _ => a i) (b := fun _ => b i) (one (f i)) () = dims f i := by
  have eq : sizes (a := fun _ => a i) (b := fun _ => b i) (one (f i)) () = sizes f i := by
    funext j
    unfold sizes seen
    rw [reached_one]
  unfold dims
  rw [eq]

end RadicalPass.Route

end GI.LogSquared.FrameRAM
end
