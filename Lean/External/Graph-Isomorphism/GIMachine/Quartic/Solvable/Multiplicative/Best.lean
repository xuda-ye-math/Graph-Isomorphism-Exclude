module

public import GIMachine.Quartic.Solvable.Multiplicative.Generators
public import GIMachine.Quartic.Solvable.Multiplicative.Select

@[expose] public section

/-!
# The paired element of maximal primary height

For a fixed prime it suffices to compare the orders of the projected
images. These are small, and raising the prime to the original height
preserves both comparisons and ties.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport

theorem select_order {Y : Type} [One Y] {r : ℕ} (hr : r.Prime) (u : Y → ℕ) (l : List Y) :
    selectMax (fun y => r ^ u y) l = selectMax u l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [selectMax,ih,Nat.pow_le_pow_iff_right hr.one_lt]

namespace Inputs

variable {α : Type} {Γ : Context α} {v : α → View} {s : ∀ a, List (v a).G}
    {H : α → Type} [∀ a, CommGroup (H a)] [∀ a, Finite (H a)] [∀ a, DecidableEq (H a)]
    {f : ∀ a, (v a).G →* H a} {encode : ∀ a, H a → Bits}
    (I : Inputs Γ v s f encode) {r : α → ℕ}

include I

theorem best (hr : Num Γ r) (prime : ∀ a, (r a).Prime) :
    Num Γ (fun a => primarySize (v a).n.factorial (pairs (s a) (f a)) (r a)) ∧
    Word Γ (fun a => source (v a) (bestPair (v a).n.factorial (pairs (s a) (f a)) (r a)).1) ∧
    Word Γ (fun a => encode a (bestPair (v a).n.factorial (pairs (s a) (f a)) (r a)).2) := by
  let z := fun a (g : (v a).G) => (g,f a g)
  let score := fun a (y : (v a).G × H a) =>
    r a ^ height (r a) (v a).n.factorial y.2
  let rank := fun a (y : (v a).G × H a) => height (r a) (v a).n.factorial y.2
  have limit (a : α) (x : (v a).G) (_ : x ∈ s a) : score a (z a x) ≤ (v a).n + 1 :=
    (score_eq (v a) (f a) x (prime a)).le.trans (image_order_le (v a) (f a) x (prime a))
  have initial (a : α) : score a 1 = 1 := by
    have h := score_eq (v a) (f a) 1 (prime a)
    rw [map_one,one_pow,orderOf_one] at h
    exact h
  have S := source_data v I.degree
  obtain ⟨C,hC,sc⟩ := S.size
  obtain ⟨B,hB,sb⟩ := I.scalar.size
  have ha := I.degree.add (Num.const Γ 1)
  have hs := I.scores hr prime
  obtain ⟨h₀,h₁⟩ := select_word s z score (fun a y => source (v a) y.1) I.count ha hC
    limit (fun a y => sc a y.1) initial S.one hs I.source_words
  have h₂ := (select_word s z score (fun a y => encode a y.2) I.count ha hB
    limit (fun a y => sb a y.2) initial I.scalar.one hs I.images).2
  have eq (a : α) : selectMax (score a) ((s a).map (z a)) =
      bestPair (v a).n.factorial (pairs (s a) (f a)) (r a) :=
    select_order (prime a) (rank a) _
  refine ⟨h₀.congr ?_,h₁.congr ?_,h₂.congr ?_⟩ <;> intro a <;> rw [eq]
  rfl

theorem parts (hr : Num Γ r) (prime : ∀ a, (r a).Prime) :
    Word Γ (fun a => source (v a) (part (v a).n.factorial (pairs (s a) (f a)) (r a)).1) ∧
    Word Γ (fun a => encode a (part (v a).n.factorial (pairs (s a) (f a)) (r a)).2) := by
  let w := fun a => bestPair (v a).n.factorial (pairs (s a) (f a)) (r a)
  obtain ⟨_,hs,hi⟩ := I.best hr prime
  exact ⟨(source_data v I.degree).factorial_part (fun a => (w a).1) hs I.degree hr prime,
    I.scalar.factorial_part (fun a => (w a).2) hi I.degree hr prime⟩

theorem sizes_word :
    Word Γ (fun a => Codec.nat.list.put (sizes (v a).n (s a) (f a))) := by
  let l := fun a => smallPrimes (v a).n
  have h := primes I.degree
  refine map_nats l _ (Restrict.count_num h)
    ((I.liftFin (fun a => (l a).length)).best (values h) ?_).1
  exact fun z => (mem_smallPrimes.mp (List.get_mem _ _)).1

end Inputs
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
