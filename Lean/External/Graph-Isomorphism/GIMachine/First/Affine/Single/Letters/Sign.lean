module

public import GIMachine.First.Scan.Permutations
public import GIMachine.First.Atom.Prime.Arithmetic
public import GITheory.Table.Label.Orientation
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Parity from an ordered table

For each ordered pair of positions, count one if their order is
reversed. The remainder modulo two determines the image of either
orientation point. This also works on the empty letter domain.
-/

namespace GI.RAM.First.Affine.Single.Letters

open Formula Equiv GI.Tables.Label.Letters

variable {m : ℕ}

def inversions (f : Perm (Fin m)) :=
  ∑ j : Fin m, ∑ i : Fin m, if i < j then (if f i < f j then 0 else 1) else 0

theorem sign_count (f : Perm (Fin m)) : f.sign = (-1) ^ inversions f := by
  rw [Perm.sign_eq_prod_prod_Iio,inversions,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  have h : Finset.Iio j = Finset.univ.filter (fun i => i < j) := by ext; simp
  rw [h,Finset.prod_filter,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hij : i < j
  · by_cases hfi : f i < f j <;> simp [hij,hfi]
  · simp [hij]

theorem sign_value (f : Perm (Fin m)) (j : Fin 2) :
    (signCode (f.sign * signCode.symm j)).val =
      if inversions f % 2 = 0 then j.val else 1 - j.val := by
  have hp (t : ℕ) : (-1 : ℤˣ) ^ t = (-1) ^ (t % 2) := by
    calc
      _ = (-1 : ℤˣ) ^ (t % 2 + 2 * (t / 2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (-1 : ℤˣ)^2 = 1 from by decide,one_pow,mul_one]
  rw [sign_count,hp]
  rcases Nat.mod_two_eq_zero_or_one (inversions f) with h | h <;>
    rw [h] <;> fin_cases j <;> decide

variable {α : Type} {Γ : Context α} {n : α → ℕ} {f : ∀ i, Perm (Fin (n i))}

theorem inversions_num (hn : Num Γ n) (hf : Scan.Table Γ f) :
    Num Γ (fun i => inversions (f i)) := by
  let m := fun j : Σ i, Fin (n i) => n j.1
  let j := Num.finIndex Γ n
  let k := Num.finIndex (Γ.bindFin n) m
  have fj := (hf.liftFin n).apply (j := Sigma.snd) j
  have fk := ((hf.liftFin n).liftFin m).apply (j := Sigma.snd) k
  have h := k.iteLt (j.liftFin m)
    (fk.iteLt (fj.liftFin m) (Num.const _ 0) (Num.const _ 1)) (Num.const _ 0)
  exact Num.sumFin hn (f := fun i j =>
    ∑ k : Fin (n i), if k < j then (if f i k < f i j then 0 else 1) else 0)
    (Num.sumFin (hn.liftFin n) (f := fun j k =>
      if k < j.2 then (if f j.1 k < f j.1 j.2 then 0 else 1) else 0) h)

theorem orientation_num (hn : Num Γ n) (hf : Scan.Table Γ f) {j : α → Fin 2}
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (signCode ((f i).sign * signCode.symm (j i))).val) := by
  have count := inversions_num hn hf
  have e := Num.const Γ 2
  have odd : Num Γ (fun i => inversions (f i) % 2) := by
    apply (count.sub (e.mul (Atom.Prime.divide count e))).congr
    intro i
    have := Nat.mod_add_div (inversions (f i)) 2
    omega
  exact (odd.iteEq (Num.const _ 0) hj ((Num.const _ 1).sub hj)).congr
    (fun i => (sign_value (f i) (j i)).symm)

end GI.RAM.First.Affine.Single.Letters
