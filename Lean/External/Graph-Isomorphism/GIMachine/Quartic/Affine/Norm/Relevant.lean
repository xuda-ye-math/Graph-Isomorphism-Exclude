module

public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic
public import GIMachine.Quartic.Binary.Division
public import GIMachine.First.Atom.Pointwise.Select

@[expose] public section

/-!
# The ordered prime divisors of the relative degree

The original merge uses the deduplicated list of prime factors.
A stable filter of the small primes gives exactly that list, including
its order. No prime factorization of a field size is performed.
-/

namespace GI.RAM.Quartic.Norm

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Formula First
open First.Quartic.Inflation.Solvable.Multiplicative

theorem relevant_filter (m : ℕ) :
    relevant m = (smallPrimes m).filter fun r => decide (r ∣ m) := by
  have sorted : (relevant m).SortedLE :=
    ((Nat.primeFactorsList_sorted m).pairwise.sublist (List.dedup_sublist _)).sortedLE
  have lt : (relevant m).SortedLT := sorted.sortedLT_of_nodup (List.nodup_dedup _)
  apply lt.pairwise.eq_of_mem_iff
  · exact List.pairwise_lt_range.sublist
      ((List.filter_sublist ..).trans (List.filter_sublist ..))
  intro r
  rw [List.mem_filter,mem_smallPrimes,decide_eq_true_eq]
  by_cases hm : m = 0
  · subst m
    simp [relevant]
    exact fun hp => hp.ne_zero
  rw [mem_relevant hm]
  exact ⟨fun h => ⟨⟨h.1,Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h.2⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

theorem prime_of_mem {m r : ℕ} (h : r ∈ relevant m) : r.Prime := by
  rw [relevant_filter,List.mem_filter,mem_smallPrimes] at h
  exact h.1.1

theorem relevant_word {α : Type} {Γ : Context α} {m : α → ℕ} (hm : Num Γ m) :
    Word Γ (fun a => Codec.nat.list.put (relevant (m a))) := by
  let l := fun a => smallPrimes (m a)
  have hl := primes hm
  have hr := values hl
  have test := Binary.dvd (Binary.ofNum hr)
    (Binary.ofNum (hm.liftFin (fun a => (l a).length)))
  have ok := Atom.Pointwise.select (l := l) (fun a r => decide (r ∣ m a))
    (fun _ => Codec.nat.put) (Restrict.count_num hl)
    (test.congr fun z => by
      by_cases hw : (l z.1).get z.2 ∣ m z.1
      · rw [Image.bit_true hw,decide_eq_true hw]; rfl
      · rw [Image.bit_false hw,decide_eq_false hw]; rfl) hr.put
  exact ok.congr fun a => congrArg Codec.nat.list.put (relevant_filter (m a)).symm

end GI.RAM.Quartic.Norm
