module

public import Isomorphism.LogSquared.LightRAM.RootLaunch
public import Isomorphism.LogSquared.LightRAM.Frame

@[expose] public section

/-! # Build the selector and the framed packet for all initial calls -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module GI.Position.BudgetTest

namespace Root
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {t : α → ℕ} {x : ∀ i, Root (t i)} {aux : Solver}

namespace Data

variable (h : Data Γ x) (aux : Solver) {m ℓ : α → ℕ}
    (hl : ∀ i, 0 < ℓ i) (eq : ∀ i, t i = ℓ i + height (m i))
    (hm : ∀ i, (x i).N.degree ≤ m i)
include h

set_option maxHeartbeats 650000 in
theorem initial : Initial aux Γ (r := fun i => (x i).job aux (hl i) (eq i))
    (fun i => (x i).selector aux (hl i) (eq i) (hm i)) := by
  have ht : t = fun i => ℓ i + height (m i) := funext eq
  subst t
  let j := fun i => (x i).job aux (hl i) (eq i)
  have w : Wire Γ j :=
    ⟨h.field.prime,h.n,h.m,h.degree,h.width,h.actual,h.ambient,h.anchors,
      ⟨h.flags,h.fibers⟩,h.source,h.target,
      Wire.coefficientWord (x := j) h.n h.m h.columns,
      Wire.imagesWord (x := j) h.n h.images⟩
  exact ⟨fun i => (x i).valid aux (hl i) (eq i),w,h.field,h.n,
    fun {_ _ _} inc => h.act inc,
    ⟨h.degree,h.time,h.scale,h.sizes,h.marks,outer h.degree h.width h.actual,h.room⟩,
    fun i => (x i).size aux (hl i) (eq i)⟩

theorem compute (a : LightRAM.Cells aux) (b : Restores aux)
    (room : ∀ i, height (x i).N.degree < t i) :
    Word Γ (fun i => (x i).output aux) := by
  have hl := fun i => Nat.sub_pos_of_lt (room i)
  have eq := fun i => (Nat.sub_add_cancel (room i).le).symm
  have u := h.initial aux hl eq (fun _ => le_rfl)
  exact (u.compute a b).congr fun i => (x i).answer aux (hl i) (eq i)

end Data
end Root

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
