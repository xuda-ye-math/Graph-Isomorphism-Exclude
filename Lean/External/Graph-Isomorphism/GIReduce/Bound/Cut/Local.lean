module

public import GIReduce.Bound.Cut.Product

@[expose] public section

/-!
# Local order bounds from the terminal blocks

Each factor acts faithfully on the fiber that supports it. Counting
permutations there is sufficient for the square-root estimate,
independent of the group's action on the other fibers.
-/

namespace GI.Faithful.Terminal

open GI.Bound

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p) (a : Fin t.m)

abbrev Fiber := {i // t.cell i = a}

def restriction : t.Part a →* Equiv.Perm (t.Fiber a) where
  toFun z := z.val.val.subtypePerm fun i => by rw [t.part_fixed]
  map_one' := by apply Equiv.ext; intro i; exact Subtype.ext rfl
  map_mul' g h := by apply Equiv.ext; intro i; exact Subtype.ext rfl

theorem restriction_injective : Function.Injective (t.restriction a) := by
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : t.cell i = a
  · exact congrArg (fun y : Equiv.Perm (t.Fiber a) => (y ⟨i,hi⟩).val) he
  · rw [t.part_outside a g _ hi,t.part_outside a h _ hi]

theorem part_card : Nat.card (t.Part a) ≤ (Nat.card (t.Fiber a)).factorial :=
  (Nat.card_le_card_of_injective _ (t.restriction_injective a)).trans_eq Nat.card_perm

theorem fiber_positive : 1 ≤ Nat.card (t.Fiber a) := by
  have : Nonempty (t.Fiber a) := ⟨t.representative a⟩
  exact Nat.card_pos

theorem fiber_degree : Nat.card (t.Fiber a) ≤ x.degree :=
  (Nat.card_le_card_of_injective (@Subtype.val _ (fun i => t.cell i = a))
    Subtype.val_injective).trans_eq (Nat.card_fin _)

theorem part_log : Nat.clog 2 (Nat.card (t.Part a)) + 1 ≤
    Nat.card (t.Fiber a) * (logSize x.degree + 1) := by
  rw [Nat.mul_add,Nat.mul_one, Nat.mul_comm _ (logSize _)]
  apply Nat.add_le_add _ (t.fiber_positive a)
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact (t.part_card a).trans ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left
    ((t.fiber_degree a).trans ((Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _))) _))

theorem local_bound : (Nat.clog 2 (Nat.card (t.Part a)) + 1)^2 ≤
    x.degree * (logSize x.degree + 1)^2 := by
  apply (Nat.pow_le_pow_left (t.part_log a) 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (t.small a)

end GI.Faithful.Terminal
