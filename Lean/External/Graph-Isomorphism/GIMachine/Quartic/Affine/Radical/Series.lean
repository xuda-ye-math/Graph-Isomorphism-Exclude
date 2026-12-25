module

public import GIMachine.Quartic.Affine.Radical.Index
public import GIMachine.First.Atom.Strip.Iterate
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# Bounded polynomial products

The array of the first m coefficients is closed under multiplication
via finite convolution. A running product of n polynomials therefore
stores exactly m field elements at every pass.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Formula Polynomial

def series {p : ℕ} (m : ℕ) (P : (ZMod p)[X]) :=
  Coeff.finVector (fun i : Fin m => P.coeff i.val)

theorem series_bound {p : ℕ} [Fact p.Prime] (m : ℕ) (P : (ZMod p)[X]) :
    (series m P).length ≤ m+1+m*p := by
  simpa only [series, Coeff.finVector, List.length_finRange] using
    Coeff.vector_length (List.finRange m) (fun i => P.coeff i.val)

theorem convolution {R : Type} [CommRing R] (P Q : R[X]) (d : ℕ) :
    (P*Q).coeff d = ∑ i : Fin (d+1), P.coeff i.val * Q.coeff (d-i.val) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * Q.coeff (d-i)) (d+1)).symm

variable {α : Type} {Γ : Context α} {p m n : α → ℕ}
    {P Q : ∀ a, (ZMod (p a))[X]}

theorem series_at (h : Word Γ (fun a => series (m a) (P a)))
    {d : α → ℕ} (hd : Num Γ d) (hbound : ∀ a, d a < m a) :
    Coeff Γ (fun a => (P a).coeff (d a)) :=
  vector_at (v := fun a (i : Fin (m a)) => (P a).coeff i.val) h
    (fun a => ⟨d a,hbound a⟩) hd

theorem series_word (hm : Num Γ m)
    (h : Coeff (Γ.bindFin m) (fun z => (P z.1).coeff z.2.val)) :
    Word Γ (fun a => series (m a) (P a)) :=
  vector_word (v := fun a (i : Fin (m a)) => (P a).coeff i.val) hm h

theorem series_one (hp : Num Γ p) (hm : Num Γ m) :
    Word Γ (fun a => series (m a) (1 : (ZMod (p a))[X])) := by
  apply series_word hm
  apply (Coeff.iteEq (Num.finIndex Γ m) (Num.const _ 0)
    (Coeff.one (hp.liftFin m)) (Coeff.zero _ _)).congr
  intro z
  exact coeff_one.symm

variable [∀ a, Fact (p a).Prime]

theorem product_at (hp : Num Γ p)
    (hP : Word Γ (fun a => series (m a) (P a)))
    (hQ : Word Γ (fun a => series (m a) (Q a)))
    {d : α → ℕ} (hd : Num Γ d) (bound : ∀ a, d a < m a) :
    Coeff Γ (fun a => (P a * Q a).coeff (d a)) := by
  let k := fun a => d a + 1
  have hi := Num.finIndex Γ k
  have hx := series_at (hP.liftFin k) hi (fun z => lt_of_le_of_lt
    (Nat.le_of_lt_succ z.2.isLt) (bound z.1))
  have hy := series_at (hQ.liftFin k) ((hd.liftFin k).sub hi)
    (fun z => lt_of_le_of_lt (Nat.sub_le _ _) (bound z.1))
  apply (Coeff.sum hp (hd.add (Num.const _ 1))
    (x := fun a i => (P a).coeff i.val * (Q a).coeff (d a-i.val))
    (hx.mul hy (hp.liftFin k))).congr
  exact fun _ => (convolution _ _ _).symm

theorem series_mul (hp : Num Γ p) (hm : Num Γ m)
    (hP : Word Γ (fun a => series (m a) (P a)))
    (hQ : Word Γ (fun a => series (m a) (Q a))) :
    Word Γ (fun a => series (m a) (P a * Q a)) :=
  series_word hm (product_at (hp.liftFin m) (hP.liftFin m) (hQ.liftFin m)
    (Num.finIndex Γ m) (fun z => z.2.isLt))

end GI.RAM.Quartic.Affine.Radical
