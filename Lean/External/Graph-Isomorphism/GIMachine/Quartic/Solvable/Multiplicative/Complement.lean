module

public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Taking a complementary power

For each factor read its largest divisor coprime to the specified
prime. Applying these powers successively gives the complementary
power of the product, including the factorial of the source degree.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Atom Image GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {m n r : α → ℕ}

theorem divides (hm : Num Γ m) (hn : Num Γ n) :
    Num Γ (fun a => bit (m a ∣ n a)) := by
  apply ((hm.mul (Prime.divide hn hm)).iteEq hn (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  split
  · rename_i h
    exact (bit_true (show m a ∣ n a from ⟨_,h.symm⟩)).symm
  exact (bit_false (fun h => ‹_ ≠ _› (Nat.mul_div_cancel' h))).symm

theorem coprime_part (hr : Num Γ r) (hm : Num Γ m)
    (prime : ∀ a, (r a).Prime) (pos : ∀ a, m a ≠ 0) :
    Num Γ (fun a => ordCompl[r a] (m a)) := by
  let i : ∀ a, Fin (m a + 1) := fun a => ⟨m a - ordCompl[r a] (m a),Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  let q := fun a (j : Fin (m a + 1)) => (m a-j.val) ∣ m a ∧ ¬ r a ∣ (m a-j.val)
  have hi (a : α) : m a - (i a).val = ordCompl[r a] (m a) :=
    Nat.sub_sub_self (Nat.ordCompl_le _ _)
  have hit (a : α) : q a (i a) := by
    unfold q
    rw [hi]
    exact ⟨Nat.ordCompl_dvd _ _,Nat.not_dvd_ordCompl (prime a) (pos a)⟩
  have miss (a : α) (j : Fin (m a+1)) (hj : j.val < (i a).val) : ¬ q a j := by
    rintro ⟨hd,hn⟩
    have h := Nat.le_of_dvd (Nat.ordCompl_pos _ (pos a)) (Nat.dvd_ordCompl_of_dvd_not_dvd hd hn)
    have hx := hi a
    have he := Nat.sub_le (m a) (ordCompl[r a] (m a))
    change (i a).val ≤ m a at he
    omega
  let k := fun a => m a + 1
  have d := (hm.liftFin k).sub (Num.finIndex Γ k)
  have hp := bit_and (divides d (hm.liftFin k)) (bit_not (divides (hr.liftFin k) d))
  exact (hm.sub (firstFin (p := q) (hm.add (Num.const _ 1)) hp i hit miss)).congr hi

theorem complement_product (r : ℕ) (l : List ℕ) :
    (l.map (fun n => ordCompl[r] n)).prod = ordCompl[r] (l.prod) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,List.prod_cons,ih,Nat.ordCompl_mul]

theorem complement_word (l : α → List ℕ)
    (hl : Word Γ (fun a => Codec.nat.list.put (l a))) (hr : Num Γ r)
    (prime : ∀ a, (r a).Prime) (pos : ∀ a, (l a).prod ≠ 0) :
    Word Γ (fun a => Codec.nat.list.put ((l a).map (fun x => ordCompl[r a] x))) := by
  refine map_nats l _ (Restrict.count_num hl)
    (coprime_part (hr.liftFin _) (values hl) (fun z => prime z.1) ?_)
  intro z he
  exact pos z.1 (List.prod_eq_zero (he ▸ (l z.1).get_mem z.2))

theorem factorial_list (hn : Num Γ n) :
    Word Γ (fun a => Codec.nat.list.put ((List.range (n a)).map Nat.succ)) := by
  apply map_nats (fun a => List.range (n a)) (fun _ => Nat.succ)
    (hn.congr (fun _ => List.length_range.symm))
  apply ((Num.finIndex Γ _).add (Num.const _ 1)).congr
  intro z
  simp

theorem factorial_prod (n : ℕ) : ((List.range n).map Nat.succ).prod = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.prod_append,ih,Nat.factorial_succ,
      List.map_singleton,List.prod_singleton,Nat.mul_comm]

namespace Data

variable {H : α → Type} [∀ a, Group (H a)] {encode : ∀ a, H a → Bits} (D : Data Γ H encode)

include D

theorem complementary (x : ∀ a, H a) (l : α → List ℕ)
    (hx : Word Γ (fun a => encode a (x a))) (hl : Word Γ (fun a => Codec.nat.list.put (l a)))
    (hr : Num Γ r) (prime : ∀ a, (r a).Prime) (pos : ∀ a, (l a).prod ≠ 0) :
    Word Γ (fun a => encode a (x a ^ complementAt (r a) (l a).prod)) := by
  apply (D.pow_list x _ hx (complement_word l hl hr prime pos)).congr
  intro a
  rw [complement_product,complementAt,exponentAt_eq (prime a) (pos a)]

theorem factorial_part (x : ∀ a, H a)
    (hx : Word Γ (fun a => encode a (x a))) (hn : Num Γ n)
    (hr : Num Γ r) (prime : ∀ a, (r a).Prime) :
    Word Γ (fun a => encode a (x a ^ complementAt (r a) (n a).factorial)) := by
  refine (D.complementary x _ hx (factorial_list hn) hr prime
    (fun a => by rw [factorial_prod]; exact Nat.factorial_ne_zero _)).congr ?_
  intro a
  rw [factorial_prod]

end Data
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
