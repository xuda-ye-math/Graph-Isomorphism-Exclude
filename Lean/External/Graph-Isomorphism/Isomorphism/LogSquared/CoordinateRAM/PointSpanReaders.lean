module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanSchedule

@[expose] public section

/-! # Reduce all reached span calls to product leaves under context extension -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

variable {u : ∀ i, Stored (d i)} (w : ∀ i, ProductWork (u i))

def ReadLeaves (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ p : ∀ i, Reached (d (e i)), Visible p Δ → Leaves (fun i => w (e i)) p Δ

theorem spans (h : JobTape.PreparedRow Γ x r) (p : Num Γ (fun i => rowCap (x i).u (r i)))
    (t : CoverTests Γ x) (c : CutRow.Colors Γ x) (s : CutRow.SameColors Γ x)
    (read : ReadLeaves w Γ) : ReadSpans u Γ := by
  intro β Δ e inc a v
  obtain ⟨m,hm,le⟩ := h.room
  have g := RosterRead.generators (x := fun i => x (e i)) (d := fun i => d (e i)) (l := a)
    v (h.tests.pull inc) ⟨_,hm.weaken inc,fun i => le (e i)⟩
    (t.pull inc) (c.pull inc) (s.pull inc)
  obtain ⟨n,hn,b⟩ := h.cap
  exact readSpan (l := a) (u := fun i => u (e i)) (fun i => w (e i))
    (h.tests.pull inc) (p.weaken inc) (g.fixed (h.tests.pull inc) (hn.weaken inc)
      (fun i => b (e i))) v (read inc a v)

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
