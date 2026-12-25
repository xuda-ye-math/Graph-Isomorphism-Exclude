module

public import GIMachine.Graph.Rooted.Formula.Iterate
public import GIMachine.Graph.Rooted.Formula.Tabulate
public import GIModel.Cost

@[expose] public section

/-!
# The exact binary ceiling logarithm

For the logarithm test, doubling stops at the supplied threshold.
Consequently every intermediate number in this formula is bounded
by the input. The later uncapped expansion has its own machine loop.
-/

namespace GI.RAM.First.Cap

open Formula

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

theorem fixed_power (hn : Num Γ n) (k : ℕ) : Num Γ (fun a => (n a)^k) := by
  induction k with
  | zero => exact (Num.const Γ 1).congr (fun a => (Nat.pow_zero _).symm)
  | succ k ih => exact (ih.mul hn).congr (fun _ => (Nat.pow_succ _ _).symm)

theorem minimum (hn : Num Γ n) (hm : Num Γ m) : Num Γ (fun a => min (n a) (m a)) :=
  (hn.iteLe hm hn hm).congr (fun _ => (min_def ..).symm)

theorem capped_step (n i : ℕ) :
    min n (min n (2^i) * 2) = min n (2^(i+1)) := by
  rw [Nat.pow_succ]
  omega

theorem capped (hn : Num Γ n) (hm : Num Γ m) :
    Num Γ (fun a => min (n a) (2^(m a))) := by
  let v := fun a i => ones (min (n a) (2^i))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have init := minimum hn (Num.const Γ 1)
  refine Word.iterate (v := v) init.ones hm ?_ hn ?_
  · have h : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
    have u : Num Δ (fun z => min (n z.1) (2^z.2)) := Word.input Δ none
    exact ((minimum h (u.mul (Num.const Δ 2))).congr (fun _ => capped_step _ _)).ones
  · intro a i _
    unfold v
    rw [ones_length]
    exact min_le_left _ _

theorem log_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem log_count (n : ℕ) :
    (∑ i ∈ Finset.range n, if min n (2^i) < n then 1 else 0) = Nat.clog 2 n := by
  rw [← Finset.sum_filter]
  have he : {i ∈ Finset.range n | min n (2^i) < n} = Finset.range (Nat.clog 2 n) := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,
      Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    have h := Nat.lt_two_pow_self (n := i)
    omega
  rw [he]
  simp

theorem log_num (hn : Num Γ n) : Num Γ (fun a => Nat.clog 2 (n a)) :=
  (Num.sum' hn ((capped hn.lift (Num.index Γ)).iteLt hn.lift
    (Num.const _ 1) (Num.const _ 0))).congr (fun _ => log_count _)

theorem square (hn : Num Γ n) : Num Γ (fun a => (Scales.mk (n a)).r ^ 2) :=
  fixed_power (log_num (hn.add (Num.const _ 2))) 2

end GI.RAM.First.Cap
