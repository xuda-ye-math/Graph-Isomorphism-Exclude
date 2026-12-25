module

public import Isomorphism.LogSquared.ModelRAM.Rows

@[expose] public section

/-! # The uniform input bounds for enumerating matrices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

def Format.size (b : Format) := b.table.rows.length

theorem Format.size_eq (b : Format) : b.size = b.p ^ b.a :=
  b.table.length.trans (PowerCode.size b.p b.a)

theorem Format.size_pos (b : Format) : 0 < b.size := by
  rw [b.size_eq]
  exact pow_pos b.prime.out.pos _

structure Space (Γ : Formula.Context α) (u : α → Format) (m : α → ℕ) : Prop where
  field : Supply Γ u
  dim : Num Γ m
  count : Num Γ (fun i => (u i).size ^ (m i * m i))

open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
variable {u : α → Format} {m : α → ℕ}

theorem space {t : α → ℕ} (n : Num Γ t) (j : ∀ i, Trial (t i))
    (h : Given Γ (fun i => (j i).val)) :
    Space Γ (fun i => Format.ofTrial (j i)) (fun i => (j i).val.m) := by
  refine ⟨supply n j h,h.dim,(matrix_count n j h).congr ?_⟩
  intro i
  rw [Format.size_eq]
  rfl

theorem Space.row_count (s : Space Γ u m) :
    Num Γ (fun i => (u i).size ^ m i) := by
  apply Radix.bounded s.count (Binary.pow (Binary.ofNum s.field.table.count) s.dim)
  intro i
  exact Nat.pow_le_pow_right (u i).size_pos (by cases m i <;> nlinarith)

theorem Space.rows (s : Space Γ u m) :
    Archive.Visible Γ (fun i => packRow (u i).pack)
      (fun i => tuples (u i).table.rows (m i)) :=
  tuple_rows s.field.table s.dim s.row_count (fun i => (u i).size_pos)

end GI.LogSquared.Wide.Wire.ModelPlay
end
