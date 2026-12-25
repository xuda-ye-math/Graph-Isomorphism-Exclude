module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockFrame

@[expose] public section

/-! # Restrict the full heavy action to a reached eligible group -/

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

open PrefixRead
namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {l : Reached d} {u : Stored d} (b : l.Hit u)
namespace Hit

theorem in_row (m : (globalHeavy a.D).Frame) (g : l.Eligible u) :
    embed a.D (space u) l.k.val (spaceAt a.D (space u) u.left l.k) g ∈
      (globalHeavy a.D).row m ↔ g ∈ b.deck.A.row m := by
  change _ ↔ g ∈ (localHeavy a.D (space u) l.k.val (spaceAt a.D (space u) u.left l.k)).row m
  simp only [GI.LogSquared.Positions.Named.row,Subgroup.mem_iInf]
  rfl

end Hit
end Reached

end BranchPlan

theorem FixedLetters.pull
    (h : FixedLetters Γ x) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (j : Inclusion Γ Δ e) : FixedLetters Δ (fun i => x (e i)) where
  vector {_} {_} {f} k := h.vector (e := e ∘ f)
    ⟨k.port ∘ j.port,fun z i => (k.value (j.port z) i).trans (j.value z (f i))⟩
  form {_} {_} {f} k := h.form (e := e ∘ f)
    ⟨k.port ∘ j.port,fun z i => (k.value (j.port z) i).trans (j.value z (f i))⟩

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
