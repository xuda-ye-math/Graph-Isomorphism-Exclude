module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRowInstall

@[expose] public section

/-! # Restrict the two remaining operations to successfully aligned rows -/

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


variable (u : ∀ i, Stored (d i))

def ReadRows (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ p : ∀ i, Reached (d (e i)), Visible p Δ →
    ∀ b : ∀ i, (p i).Hit (u (e i)), Aligned b Δ → RowAccess b Δ

theorem prefixesFromRows (h : Names Γ x) (s : Sizes Γ x)
    (cap : JobTape.HasRoom Γ x) (width : Num Γ r) (room : JobTape.Room Γ r)
    (price : Num Γ (fun i => rowCap (x i).u (r i)))
    (rows : ReadRows u Γ) : ReadPrefixes u Γ := by
  apply readPrefixes u h.toLengths cap
  intro β Δ e inc p hp v hv
  obtain ⟨m,hm,hb⟩ := cap
  apply prefixOfRows v (h.pull inc) (s.pull inc) hv ⟨_,hm.weaken inc,fun i => hb (e i)⟩
    (width.weaken inc) (room.pull inc) (price.weaken inc)
  intro γ Θ f j
  have k : Inclusion Γ Θ (e ∘ f) :=
    ⟨j.port ∘ inc.port,fun z i => (j.value (inc.port z) i).trans (inc.value z (f i))⟩
  exact rows k (fun i => p (f i)) (Visible.pull p hp j) (fun i => v (f i)) (Aligned.pull v hv j)

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
