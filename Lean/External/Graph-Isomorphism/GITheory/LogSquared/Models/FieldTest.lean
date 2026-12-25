module

public import GITheory.LogSquared.Models.PowerCode

@[expose] public section

/-!
# Validation and inversion by a bounded scan of power coordinates
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open Module

namespace PowerCode

variable {p a : ℕ} [Fact p.Prime] [NeZero a]

structure Valid (c : Word p a) : Prop where
  assoc : ∀ x y z, product c (product c x y) z = product c x (product c y z)
  comm : ∀ x y, product c x y = product c y x
  identity : ∀ x, product c (unitVector 0) x = x
  distrib : ∀ x y z, product c x (y+z) = product c x y + product c x z
  inverse : ∀ x, x ≠ 0 → ∃ y, product c x y = unitVector 0

def testField (c : Word p a) : Bool :=
  let u := words p a
  (u.all fun x => u.all fun y => u.all fun z =>
    decide (product c (product c x y) z = product c x (product c y z))) &&
  (u.all fun x => u.all fun y => decide (product c x y = product c y x)) &&
  (u.all fun x => decide (product c (unitVector 0) x = x)) &&
  (u.all fun x => u.all fun y => u.all fun z =>
    decide (product c x (y+z) = product c x y + product c x z)) &&
  (u.all fun x => decide (x = 0) || (u.any fun y => decide (product c x y = unitVector 0)))

theorem testField_iff (c : Word p a) : testField c = true ↔ Valid c := by
  simp only [testField,Bool.and_eq_true,List.all_eq_true,words_all,forall_const,
    decide_eq_true_eq,Bool.or_eq_true,List.any_eq_true,true_and,or_iff_not_imp_left]
  exact ⟨fun ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ => ⟨h₁,h₂,h₃,h₄,h₅⟩,
    fun h => ⟨⟨⟨⟨h.assoc,h.comm⟩,h.identity⟩,h.distrib⟩,h.inverse⟩⟩

def reciprocal (c x : Word p a) : Word p a :=
  if x = 0 then 0 else
    ((words p a).find? fun y => decide (product c x y = unitVector 0)).getD 0

theorem Valid.cancel {c : Word p a} (h : Valid c) (x : Word p a) (hx : x ≠ 0) :
    product c x (reciprocal c x) = unitVector 0 := by
  unfold reciprocal
  rw [ite_eq_right hx]
  cases he : (words p a).find? (fun y => decide (product c x y = unitVector 0)) with
  | none =>
    obtain ⟨y,hy⟩ := h.inverse x hx
    exact (List.find?_eq_none.mp he y (words_all y) (decide_eq_true hy)).elim
  | some y =>
    have hy := List.find?_some he
    exact of_decide_eq_true hy

end PowerCode

end GI.LogSquared.Models

