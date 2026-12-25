module

public import GIMachine.Quartic.Elimination.Data
public import GIMachine.Quartic.Field.Rows

@[expose] public section

/-!
# A polynomial bound for every elimination state

The working rank can never exceed the number of active tests. The two
input tables keep their original dimensions through the whole loop.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

def capacity (p n k : ℕ) := n + 1 + n * (k + 1 + k * p)

def bound (p n m k : ℕ) :=
  2 * capacity p n m + 1 + (2 * capacity p n k + 1 + capacity p m k)

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (cs ds : List (V →ₗ[ZMod p] ZMod p)) (xs : List V)

theorem rows_length : (rows cs xs).length ≤ capacity p xs.length cs.length :=
  Coeff.matrix_length xs cs (fun x f => f x)

theorem stage_bound (i : ℕ) :
    (stage cs ds xs i).length ≤ bound p xs.length cs.length ds.length := by
  let l := cs.take i
  have a := rows_length cs (retained l xs)
  have b := rows_length ds (retained l xs)
  rw [retained_length] at a b
  have hl : (saved l xs).length ≤ cs.length :=
    (saved_length l xs).trans (List.length_take_le' _ _)
  have c : (rows ds (saved l xs)).length ≤ capacity p cs.length ds.length :=
    (rows_length ds (saved l xs)).trans
      (Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl))
  rw [stage,frame,First.Labels.pair_length,First.Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _) c)

open Formula

variable {α : Type} {Γ : Context α} {p n m k : α → ℕ}

theorem capacity_num (hp : Num Γ p) (hn : Num Γ n) (hk : Num Γ k) :
    Num Γ (fun a => capacity (p a) (n a) (k a)) :=
  (hn.add (Num.const _ 1)).add (hn.mul ((hk.add (Num.const _ 1)).add (hk.mul hp)))

theorem bound_num (hp : Num Γ p) (hn : Num Γ n) (hm : Num Γ m) (hk : Num Γ k) :
    Num Γ (fun a => bound (p a) (n a) (m a) (k a)) :=
  (((Num.const _ 2).mul (capacity_num hp hn hm)).add (Num.const _ 1)).add
    ((((Num.const _ 2).mul (capacity_num hp hn hk)).add (Num.const _ 1)).add
      (capacity_num hp hm hk))

end GI.RAM.Quartic.Elimination
