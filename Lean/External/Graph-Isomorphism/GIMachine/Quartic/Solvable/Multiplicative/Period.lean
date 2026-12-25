module

public import GIMachine.Quartic.Solvable.Multiplicative.Complement
public import GIMachine.First.Atom.Prime.Period

@[expose] public section

/-!
# A unary bound for each primary image order

If a permutation has nontrivial prime-power order, some point is
moved by the preceding power. Its period is then the entire order.
The trivial permutation on the empty set accounts for the extra one.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Atom GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport

theorem prime_power_order {n r k : ℕ} (g : Perm n) (hr : r.Prime)
    (he : orderOf g = r^k) : orderOf g ≤ n+1 := by
  cases k with
  | zero => rw [he,pow_zero]; omega
  | succ k =>
    by_contra! h
    have hg : g ^ (r ^ k) = 1 := by
      apply Equiv.ext
      intro i
      apply (Prime.fixes g i _).mpr
      have hd := Prime.period_dvd g i.val
      rw [he] at hd
      obtain ⟨j,hj,hp⟩ := (Nat.dvd_prime_pow hr).mp hd
      rw [hp]
      apply Nat.pow_dvd_pow
      have lt := (Prime.period_le g i.val).trans_lt h
      rw [hp,he] at lt
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hr.one_lt).mp lt)
    have le := Nat.le_of_dvd (pow_pos hr.pos k) (orderOf_dvd_of_pow_eq_one hg)
    rw [he] at le
    exact (Nat.pow_lt_pow_right hr.one_lt k.lt_succ_self).not_ge le

variable {K : Type} [Group K]

theorem killed (v : View) (f : v.G →* K) (g : v.G) :
    f g ^ v.n.factorial = 1 := by
  have h := pow_bound v.D.ρ v.D.faithful f g
  rwa [v.size] at h

theorem image_order_le (v : View) (f : v.G →* K) (g : v.G) {r : ℕ} (hr : r.Prime) :
    orderOf (f g ^ complementAt r v.n.factorial) ≤ v.n+1 := by
  let c := complementAt r v.n.factorial
  have hk := projected_order hr (Nat.factorial_ne_zero v.n) (v.act g) (killed v v.act g)
  have hd : orderOf (f g ^ c) ∣ orderOf (v.act g ^ c) := by
    rw [orderOf_dvd_iff_pow_eq_one,← map_pow,← map_pow]
    have hh : (g ^ c) ^ orderOf (v.act g ^ c) = 1 := by
      apply v.faithful
      rw [map_pow,map_pow,pow_orderOf_eq_one,map_one]
    rw [hh,map_one]
  exact (Nat.le_of_dvd (orderOf_pos _) hd).trans (prime_power_order _ hr hk)

theorem score_eq [Finite K] [DecidableEq K] (v : View) (f : v.G →* K) (g : v.G)
    {r : ℕ} (hr : r.Prime) :
    r ^ height r v.n.factorial (f g) = orderOf (f g ^ complementAt r v.n.factorial) := by
  rw [height_eq hr (Nat.factorial_ne_zero _) _ (killed v f g),
    projected_order hr (Nat.factorial_ne_zero _) _ (killed v f g)]

variable {α : Type} {Γ : Context α} {H : α → Type} [∀ a, Group (H a)] [∀ a, Finite (H a)]
    {encode : ∀ a, H a → Bits} {n : α → ℕ}

theorem Data.order (D : Data Γ H encode) (x : ∀ a, H a)
    (hx : Word Γ (fun a => encode a (x a))) (hn : Num Γ n)
    (bound : ∀ a, orderOf (x a) ≤ n a) : Num Γ (fun a => orderOf (x a)) := by
  let i : ∀ a, Fin (n a) := fun a => ⟨orderOf (x a)-1,by
    have := orderOf_pos (x a)
    have := bound a
    omega⟩
  have hi (a : α) : (i a).val + 1 = orderOf (x a) :=
    Nat.sub_add_cancel (orderOf_pos _)
  let good := fun a (j : Fin (n a)) => (x a) ^ (j.val+1) = 1
  have hit (a : α) : good a (i a) := by
    unfold good
    rw [hi,pow_orderOf_eq_one]
  have miss (a : α) (j : Fin (n a)) (h : j.val < (i a).val) : ¬ good a j :=
    fun e => (Nat.succ_lt_succ h).not_ge ((hi a).le.trans
      (Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one e)))
  let D' := D.liftFin n
  have hj := (Num.finIndex Γ n).add (Num.const _ 1)
  have power := D'.power (fun z => x z.1) (hx.liftFin n) hj
  have test := D'.compare (fun z => (x z.1) ^ (z.2.val+1)) (fun _ => 1) power D'.one
  exact ((Image.firstFin (p := good) hn test i hit miss).add (Num.const _ 1)).congr hi

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
