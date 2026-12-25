module

public import GIMachine.First.Affine.Chart.Locate.Branch.Arithmetic
public import GIMachine.First.Image.Locate
public import GIMachine.Quartic.Binary.Product
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

/-!
# Exact numerical tests for alternating recognition

The natural degree is the first index at which the factorial reaches
twice the order. Only this index is stored in unary. The group orders,
factorials and comparison threshold use binary registers throughout.
-/

namespace GI.RAM.First.Affine.Chart.Locate.Branch

open Formula Image GI.Tables.Fixed.Recognition GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {d n x : α → ℕ}

theorem factorial_word (hn : Num Γ n) :
    Word Γ (fun a => Binary.code (n a).factorial) := by
  apply (Binary.prod (fun _ i => i.val + 1) hn
    ((Num.finIndex Γ n).add (Num.const _ 1))).congr
  intro a
  rw [Nat.factorial_eq_prod_range_add_one,Finset.prod_range]

theorem find_degree (hd : Num Γ d)
    (hx : Word Γ (fun a => Binary.code (x a)))
    (hn : ∀ a, 5 ≤ n a) (hle : ∀ a, n a ≤ d a)
    (he : ∀ a, 2 * x a = (n a).factorial) : Num Γ n := by
  let k := fun a => d a + 1
  let i := fun a => (⟨n a,Nat.lt_succ_of_le (hle a)⟩ : Fin (k a))
  have test := Binary.le ((Binary.double hx).liftFin k)
    (factorial_word (Num.finIndex Γ k))
  refine firstFin (hd.add (Num.const Γ 1))
    (p := fun a j => 2 * x a ≤ j.val.factorial) test i (fun a => (he a).le) ?_
  intro a j hj
  change j.val < n a at hj
  rw [he]
  have h := hn a
  exact not_le.mpr ((Nat.factorial_le (by omega : j.val ≤ n a - 1)).trans_lt
    ((Nat.factorial_lt (by omega : 0 < n a - 1)).mpr (by omega)))

theorem limit_word (hn : Num Γ n) :
    Word Γ (fun a => Binary.code (limit (n a))) := by
  apply (Binary.shift ((Num.const Γ 97).mul hn) (factorial_word (half hn))).congr
  intro a
  rw [limit,Nat.mul_comm]

end GI.RAM.First.Affine.Chart.Locate.Branch
