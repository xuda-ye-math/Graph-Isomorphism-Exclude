module

public import GIMachine.Quartic.Affine.Height.Rates.Screen
public import GIMachine.Quartic.Binary.Valuation

@[expose] public section

/-!
# Evaluating both branches of the height price

Factorials, powers of two and the dyadic interpolation are binary.
The square-root cap uses threshold comparisons against the squared
index. A unary result is formed only within the known mass or bit
length. The large slope and cutoff constants are never unary bounds.
Their exponents are fixed natural constants in the program. No instruction
queries a sporadic presentation or computes its group order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Price

open Formula Image GI.Height GI.RAM.Quartic
open GI.RAM.First.Affine.Chart.Locate.Branch (factorial_word)

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

private theorem count (n m : ℕ) :
    (∑ j ∈ Finset.range n, bit (j+1 ≤ m)) = min n m := by
  have eq (j : ℕ) : bit (j+1 ≤ m) = if j+1 ≤ m then 1 else 0 := by
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›
  simp_rw [eq]
  rw [← Finset.sum_filter]
  have e : {j ∈ Finset.range n | j+1 ≤ m} = Finset.range (min n m) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [e]
  simp

private theorem limited (hn : Num Γ n)
    (ht : Num Γ.bind (fun z => bit (z.2 + 1 ≤ m z.1))) :
    Num Γ (fun a => min (n a) (m a)) :=
  (Num.sum' hn ht).congr fun a => count (n a) (m a)

theorem capped (hn : Num Γ n) : Num Γ (fun a => cap (n a)) := by
  have slope := Binary.pow (Binary.ofNum (Num.const Γ 2)) (Num.const Γ (880 + 4 * CFSG.Scale.shift))
  have x := Binary.mul slope (Binary.ofNum hn)
  have j := Binary.ofNum ((Num.index Γ).add (Num.const Γ.bind 1))
  apply limited hn (m := fun a => Nat.sqrt (slopeSq * n a))
  apply (Binary.le (Binary.mul j j) x.lift).congr
  intro z
  rw [Nat.le_sqrt',pow_two,slopeSq_eq]

theorem cutoff_test (hn : Num Γ n) :
    Num Γ (fun a => bit (n a < cutoff)) := by
  have c := Binary.pow (Binary.ofNum (Num.const Γ 2)) (Num.const Γ (800 + 4 * CFSG.Scale.shift))
  apply (bit_not (Binary.le c (Binary.ofNum hn))).congr
  intro a
  rw [not_le,cutoff_eq]

theorem mass (hn : Num Γ n) :
    Num Γ (fun a => Alternating.massAt (n a)) := by
  have bits := Binary.log (Binary.div (factorial_word hn) (Binary.ofNum (Num.const Γ 2)))
  exact Cap.minimum bits (((Num.const Γ 256).mul (hn.sub (Num.const Γ 1))).sub (Num.const Γ 3))

theorem budget (hn : Num Γ n) :
    Word Γ (fun a => Binary.code (Dyadic.budget Alternating.coefficient (n a))) := by
  rw [Alternating.coefficient_eq]
  have two := Binary.ofNum (Num.const Γ 2)
  have c := Binary.pow two (Num.const Γ (544 + 3 * CFSG.Scale.shift))
  have x := Binary.ofNum hn
  have k := Binary.log x
  have whole := Binary.mul (Binary.ofNum (k.sub (Num.const Γ 1))) c
  have frac := Binary.div (Binary.mul c x) (Binary.pow two k)
  exact Binary.sub (Binary.add whole frac) (Binary.div c two)

theorem alternating (hn : Num Γ n) :
    Num Γ (fun a => Alternating.price (n a)) ∧
    Num Γ (fun a => bit (Alternating.TypeI (n a))) := by
  have w := budget hn
  have t := mass hn
  have raw := limited t (m := fun a => Dyadic.budget Alternating.coefficient (n a))
    (Binary.le (Binary.ofNum ((Num.index Γ).add (Num.const Γ.bind 1))) w.lift)
  exact ⟨(Num.const Γ multiplier).mul raw,
    Binary.le (Binary.ofNum (t.add (Num.const Γ 3))) w⟩

end GI.RAM.First.Quartic.Inflation.Affine.Height.Price
