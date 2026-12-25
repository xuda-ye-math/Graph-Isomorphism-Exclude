module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRowAccess

@[expose] public section

/-! # Use the row test and retrieved light answers throughout the ordered prefix scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    {u : ∀ i, Stored (d i)} {l : ∀ i, Reached (d i)}
    (b : ∀ i, (l i).Hit (u i))

open PrefixRead


theorem Aligned.pull (h : Aligned b Γ) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (j : Inclusion Γ Δ e) : Aligned (fun i => b (e i)) Δ :=
  ⟨Word.pull h.gens e j.port j.value,Word.pull h.pivot e j.port j.value⟩

theorem prefixOfRows (h : Names Γ x) (s : Sizes Γ x) (t : Aligned b Γ)
    (cap : JobTape.HasRoom Γ x) (width : Num Γ r) (room : JobTape.Room Γ r)
    (price : Num Γ (fun i => rowCap (x i).u (r i)))
    (rows : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      RowAccess (fun i => b (e i)) Δ) :
    PrefixInputs b Γ := by
  apply prefixOfCommands b h cap width room s
  intro β Δ e j
  have z := commands (x := fun i => x (e i)) (r := r ∘ e) (d := fun i => d (e i))
    (u := fun i => u (e i)) (l := fun i => l (e i)) (fun i => b (e i))
    (h.pull j) (s.pull j) (Aligned.pull b t j) (price.weaken j) (rows j)
  dsimp only [Function.comp_def,decks] at z ⊢
  with_reducible_and_instances exact z

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
