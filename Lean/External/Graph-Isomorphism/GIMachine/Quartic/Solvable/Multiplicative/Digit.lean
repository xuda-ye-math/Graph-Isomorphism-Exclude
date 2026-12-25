module

public import GIMachine.Quartic.Solvable.Multiplicative.Image

@[expose] public section

/-!
# A bounded search for the exact digit logarithm

Each projected base has prime-power order at most the permutation
degree plus one. The specified digit logarithm is the first exponent
carrying this base to the projected target. A direct search through
the visible interval therefore returns the same integer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport

section

variable {K : Type} [CommGroup K] [Finite K] [DecidableEq K]

theorem image_primary (v : View) (s : List v.G) (f : v.G →* K)
    {r : ℕ} (hr : r.Prime) :
    let t := imageOrder v.n (pairs s f)
    let a := (imagePair v.n (pairs s f)).2
    orderOf (a ^ complementAt r t) = r ^ exponentAt r t ∧
      r ^ exponentAt r t ≤ v.n + 1 := by
  intro t a
  have ht : orderOf a = t := imagePair_order v.n _ f (paired s f) (killed v f)
  have hp : t ≠ 0 := sizes_pos v s f
  have hy : a ^ t = 1 := by rw [← ht,pow_orderOf_eq_one]
  constructor
  · rw [projected_order hr hp _ hy,ht,exponentAt_eq hr hp]
  let x := (imagePair v.n (pairs s f)).1
  have he : f x = a := imagePair_maps v.n _ f (paired s f)
  have h := image_order_le v f x hr
  rw [projected_order hr (Nat.factorial_ne_zero _) _ (killed v f _),he,ht] at h
  rwa [exponentAt_eq hr hp]

variable [IsCyclic K]

theorem digit_first {r n s : ℕ} (g y : K) (hr : r.Prime)
    (hg : orderOf g = r ^ n) (hn : r ^ n ≤ s) (hy : y ^ (r ^ n) = 1) :
    let j := digitLog r n g y
    j < s ∧ g ^ j = y ∧ ∀ i, i < j → g ^ i ≠ y := by
  obtain ⟨lt,h⟩ := digitLog_correct hr.pos n g y hg hy
  refine ⟨lt.trans_le hn,h,?_⟩
  intro i hi hi'
  have he := digitLog_pow hr.pos n g hg i (hi.trans lt)
  rw [hi'] at he
  exact hi.ne he.symm

end

variable {α : Type} {Γ : Context α} {H : α → Type}
    [∀ a, CommGroup (H a)] [∀ a, Finite (H a)] [∀ a, DecidableEq (H a)]
    [∀ a, IsCyclic (H a)] {encode : ∀ a, H a → Bits}

theorem Data.digit {r n s : α → ℕ} (D : Data Γ H encode) (g y : ∀ a, H a)
    (hg : Word Γ (fun a => encode a (g a))) (hy : Word Γ (fun a => encode a (y a)))
    (hs : Num Γ s) (hr : ∀ a, (r a).Prime)
    (order : ∀ a, orderOf (g a) = r a ^ n a) (small : ∀ a, r a ^ n a ≤ s a)
    (power : ∀ a, y a ^ (r a ^ n a) = 1) :
    Num Γ (fun a => digitLog (r a) (n a) (g a) (y a)) := by
  have law (a : α) := digit_first (g a) (y a) (hr a) (order a) (small a) (power a)
  let i : ∀ a, Fin (s a) := fun a => ⟨_,(law a).1⟩
  have D' := D.liftFin s
  have gen := D'.power (fun z => g z.1) (hg.liftFin s) (Num.finIndex Γ s)
  have hit := D'.compare (fun z => g z.1 ^ z.2.val) (fun z => y z.1) gen (hy.liftFin s)
  exact Image.firstFin (p := fun a j => g a ^ j.val = y a) hs hit i (fun a => (law a).2.1)
    (fun a j hj => (law a).2.2 j.val hj)

namespace Inputs

variable {v : α → View} {s : ∀ a, List (v a).G} {f : ∀ a, (v a).G →* H a}
    (I : Inputs Γ v s f encode) {r : α → ℕ}

include I

theorem local_lift (y : ∀ a, H a) (hy : Word Γ (fun a => encode a (y a)))
    (ok : ∀ a, y a ^ imageOrder (v a).n (pairs (s a) (f a)) = 1)
    (hr : Num Γ r) (prime : ∀ a, (r a).Prime) :
    Word Γ (fun a => source (v a) (liftAt (imageOrder (v a).n (pairs (s a) (f a)))
      (imagePair (v a).n (pairs (s a) (f a))) (y a) (r a))) := by
  let l := fun a => sizes (v a).n (s a) (f a)
  let t := fun a => (l a).prod
  let z := fun a => imagePair (v a).n (pairs (s a) (f a))
  let u := fun a => complementAt (r a) (t a)
  have pos (a : α) : t a ≠ 0 := sizes_pos (v a) (s a) (f a)
  have dom := source_data v I.degree
  obtain ⟨hs,hg⟩ := I.generator
  have hl := I.sizes_word
  have a₁ := dom.complementary (fun a => (z a).1) l hs hl hr prime pos
  have a₂ := I.scalar.complementary (fun a => (z a).2) l hg hl hr prime pos
  have a₃ := I.scalar.complementary y l hy hl hr prime pos
  have sizes (a : α) := image_primary (v a) (s a) (f a) (prime a)
  have hpow (a : α) : (y a ^ u a) ^ (r a ^ exponentAt (r a) (t a)) = 1 := by
    unfold u
    rw [← pow_mul,complement_mul (prime a) (pos a)]
    exact ok a
  have j := I.scalar.digit (n := fun a => exponentAt (r a) (t a))
    (fun a => (z a).2 ^ u a) (fun a => y a ^ u a) a₂ a₃ (I.degree.add (Num.const _ 1))
      prime (fun a => (sizes a).1) (fun a => (sizes a).2) hpow
  exact dom.power (fun a => (z a).1 ^ u a) a₁ j

end Inputs
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
