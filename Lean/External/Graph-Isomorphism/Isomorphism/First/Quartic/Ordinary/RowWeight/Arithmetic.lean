module

public import GIMachine.Quartic.Binary.Valuation
public import GIMachine.First.Image.Locate
public import GIReduce.Abelian.Heavy.Abelian

@[expose] public section

/-!
# Arithmetic for the mass of a chief section

Group orders stay binary. To value an abelian section of order dividing
the factorial of the permutation degree, only possible primes up to that
degree are tested. Logarithms to a binary base are counted by testing
powers through the binary logarithm of the argument.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic
open GI.Abelian.Heavy.Compute

variable {α : Type} {Γ : Formula.Context α} {p n m : α → ℕ}

theorem prime (hp : Num Γ p) : Num Γ (fun i => bit (p i).Prime) := by
  have htwo := Binary.ofNum (Num.const Γ 2)
  have hbound := Binary.le htwo (Binary.ofNum hp)
  have hj := Binary.ofNum (Num.finIndex Γ p)
  have test := bit_and (Binary.le (htwo.liftFin p) hj)
    (Binary.dvd hj ((Binary.ofNum hp).liftFin p))
  have hall := noneFin (p := fun i j => 2 ≤ j.val ∧ j.val ∣ p i) hp test
  apply (bit_and hbound hall).congr
  intro i
  apply congrArg bit
  apply propext
  rw [Nat.prime_def_lt']
  exact and_congr Iff.rfl ⟨fun h j hj he hd => h ⟨j,he⟩ ⟨hj,hd⟩,
    fun h j hj => h _ hj.1 j.isLt hj.2⟩

theorem valuation (hp : Num Γ p) (hn : Word Γ (fun i => Binary.code (n i)))
    (hnz : ∀ i, n i ≠ 0) :
    Num Γ (fun i => (n i).factorization (p i)) := by
  have h := Binary.exponentAt (Binary.ofNum hp) hn
  apply ((prime hp).iteEq (Num.const _ 1) h (Num.const _ 0)).congr
  intro i
  by_cases h' : (p i).Prime
  · rw [ite_eq_left (bit_true h')]
    exact FiniteAlgebra.exponentAt_eq h' (hnz i)
  rw [ite_eq_right (mt (bit_eq _).mp h'),Nat.factorization_eq_zero_of_not_prime _ h']

theorem abelian_mass (hm : Num Γ m) (hn : Word Γ (fun i => Binary.code (n i)))
    (hnz : ∀ i, n i ≠ 0) :
    Num Γ (fun i => abelian (m i) (n i)) := by
  have hj := Num.index Γ
  have e := valuation hj hn.lift (fun j => hnz j.1)
  exact (Num.sum' (hm.add (Num.const _ 1)) (e.mul (Binary.log (Binary.ofNum hj)))).congr
    fun i => (abelian_eq (m i) (n i)).symm

private theorem count (b u : ℕ) (hu : u ≤ b) :
    (∑ j ∈ Finset.range b, bit (j+1 ≤ u)) = u := by
  have he (j : ℕ) : bit (j+1 ≤ u) = if j+1 ≤ u then 1 else 0 := by
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›
  simp_rw [he]
  rw [← Finset.sum_filter]
  have eq : {j ∈ Finset.range b | j+1 ≤ u} = Finset.range u := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [eq]
  simp

theorem logarithm (hp : Word Γ (fun i => Binary.code (p i)))
    (hn : Word Γ (fun i => Binary.code (n i)))
    (hb : ∀ i, 1 < p i) (hnz : ∀ i, n i ≠ 0) :
    Num Γ (fun i => Nat.log (p i) (n i)) := by
  have a := Binary.pow hp.lift ((Num.index Γ).add (Num.const _ 1))
  have v : Num Γ.bind (fun j => bit (j.2+1 ≤ Nat.log (p j.1) (n j.1))) :=
    (Binary.le a hn.lift).congr fun j =>
      congrArg bit (propext (Nat.le_log_iff_pow_le (hb j.1) (hnz j.1)).symm)
  exact (Num.sum' (Binary.log hn) v).congr fun i =>
    count _ _ (Nat.log_anti_left (by decide : 1 < 2) (hb i))

end GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

