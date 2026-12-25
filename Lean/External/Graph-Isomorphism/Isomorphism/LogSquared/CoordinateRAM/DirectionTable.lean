module

public import Isomorphism.LogSquared.CoordinateRAM.CenterLine

@[expose] public section

/-! # Bound every shorter direction table by the original row count -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnPlay

open GI.LogSquared.Coordinates.Native.Descent
open GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Matrix Module
open scoped MatrixGroups

variable {B : α → Format} {m t j : α → ℕ}
    {v : ∀ i, Fin (t i) → (B i).K}

open GI.LogSquared.Classical.Twist.Data

theorem shortTable (s : Space Γ B m) (ht : Num Γ (fun i => t i+2))
    (le : ∀ i, t i+2 ≤ m i) :
    Archive.Visible Γ (fun i => packRow (m := t i+2) (B i).pack)
      (fun i => directions (B i).table (t i)) := by
  have v : Num Γ (fun i => (B i).size ^ (t i+2)) :=
    Radix.bounded s.row_count (Binary.pow (Binary.ofNum s.field.table.count) ht)
      (fun i => Nat.pow_le_pow_right (B i).size_pos (le i))
  exact tuple_rows s.field.table ht v (fun i => (B i).size_pos)

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (x : (B i).K), l i x = (show (B i).V from x) 0)

include base
theorem centeredRow (s : Space Γ B m) (ht : Num Γ (fun i => t i+2))
    (le : ∀ i, t i+2 ≤ m i)
    (r : ∀ i, Fin (directions (B i).table (t i)).length)
    (hr : Num Γ (fun i => (r i).val)) :
    Line Γ B (fun i => t i+2) (fun i =>
      centered (l i) ((directions (B i).table (t i)).get (r i))) :=
  centerLine l base s.field ht (fun i => (directions (B i).table (t i)).get (r i))
    ((shortTable s ht le).get r hr)

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
