module

public import GIReduce.LogSquared.Tables.LinearLift

@[expose] public section

/-!
# Enumerating coordinates for linear descent

A frame names a small dimension, a basis and an optional interchange
of vectors and covectors. Every frame gives a surjective change of
coordinates. The enumeration is independent of the subgroup being tested.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

abbrev Cut (m : ℕ) := {a : ℕ // 0 < a ∧ a ≤ m-a}
abbrev Frame (F : Type) [Field F] (m : ℕ) := Cut m × Bool × GL (Fin m) F

def cuts (m : ℕ) : List (Cut m) := Flags.select (List.range m) (fun a => 0 < a ∧ a ≤ m-a)

theorem cut_all (x : Cut m) : x ∈ cuts m := by
  apply Flags.selected
  exact List.mem_range.mpr (by have := x.property; omega)

namespace Frame
variable (z : Frame F m)

abbrev left (z : Frame F m) := z.1.val
abbrev rest (z : Frame F m) := m-z.left

theorem smaller_dim : z.rest < m := by
  have := z.1.property
  unfold rest left
  omega

theorem sum : z.left + z.rest = m := by
  have := z.1.property
  unfold rest left
  omega

def indices : Space z.left z.rest ≃ Fin m :=
  finSumFinEquiv.trans (finCongr z.sum)

def change : Special F z.left z.rest ≃* SL(m,F) :=
  let A := if z.2.1 then opposite F z.left z.rest else MulEquiv.refl _
  (A.trans (SpecialLinearGroup.reindex F z.indices)).trans (glSpecial z.2.2)

variable [DecidableEq F] (s : CoverTable F)

def frames (m : ℕ) : List (Frame F m) :=
  cuts m ×ˢ ([false,true] ×ˢ (ambient s (Equiv.refl (Fin m))).rows)

theorem all : z ∈ frames s m := by
  exact List.mem_product.mpr ⟨cut_all _,List.mem_product.mpr
    ⟨by cases he : z.2.1 <;> simp, (ambient _ _).all _⟩⟩

theorem count (m : ℕ) [Finite F] :
    (frames s m).length ≤ m * (2 * Nat.card F^(m*m)) := by
  rw [frames,List.length_product,List.length_product,CoverTable.length]
  have h : (cuts m).length ≤ m := (Flags.select_le _ _).trans (List.length_range.le)
  have hw := Nat.card_le_card_of_injective (fun g : GL (Fin m) F => g.val)
    (fun _ _ he => Units.ext he)
  rw [Matrix.card_matrix,Nat.card_fin] at hw
  exact Nat.mul_le_mul h (Nat.mul_le_mul_left _ hw)

end Frame
end GI.LogSquared.Star.Linear
