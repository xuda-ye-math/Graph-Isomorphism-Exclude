module

public import GIReduce.Algebra.Finite.Bezout
public import GIReduce.Algebra.Finite.Digits

@[expose] public section

/-!
# Constructing a finite-field norm preimage

The routine is given a basis of the top field over the prime field and
the group sizes as binary integers. All searches are in the prime-field
basis, the degree bounds of explicit polynomials, prime digits, or the
prime divisors of the relative field degree. Even evaluating a norm in
the procedure uses only powering in the top field. Abstract surjectivity
of the norm is used in the proof of the order of the projected generator.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]

def includeUnits (K L : Type*) [Field K] [Field L] [Algebra K L] : Kˣ →* Lˣ :=
  Units.map (algebraMap K L).toMonoidHom

omit [Finite K] [Finite L] in
theorem includeUnits_injective : Function.Injective (includeUnits K L) :=
  Units.map_injective (algebraMap K L).injective

omit [Finite K] in
theorem norm_power (x : Lˣ) :
    includeUnits K L (Units.map (Algebra.norm K) x) = x ^ (Nat.card Lˣ / Nat.card Kˣ) := by
  apply Units.ext
  rw [Nat.card_units, Nat.card_units, Units.val_pow_eq_pow_val]
  exact FiniteField.algebraMap_norm_eq_pow

omit [Finite K] [Finite L] in
theorem norm_scalar (v : Kˣ) :
    Units.map (Algebra.norm K) (includeUnits K L v) = v ^ finrank K L := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact Algebra.norm_algebraMap (v : K)

variable [DecidableEq L] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) L] {e : ℕ}

def liftPrime (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] (b : Fin e → L)
    (N M : ℕ) (v : Kˣ) (r : ℕ) : Lˣ :=
  if r ∣ N then
    let x := primaryUnit p b M r
    let h := x ^ (M/N)
    let y := includeUnits K L (v ^ complementAt r N)
    x ^ digitLog r (exponentAt r N) h y
  else 1

variable (b : Basis (Fin e) (ZMod p) L)

theorem liftPrime_correct (v : Kˣ) {r N M : ℕ} (hr : r.Prime)
    (hN : N = Nat.card Kˣ) (hM : M = Nat.card Lˣ) :
    Units.map (Algebra.norm K) (liftPrime p b N M v r) = v ^ complementAt r N := by
  subst N M
  unfold liftPrime
  split
  next hd =>
    have hd' : r ∣ Nat.card Lˣ := hd.trans (by
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
      rw [← hg, ← orderOf_injective (includeUnits K L) includeUnits_injective]
      exact orderOf_dvd_natCard _)
    let x := primaryUnit p b (Nat.card Lˣ) r
    let y := v ^ complementAt r (Nat.card Kˣ)
    let h := x ^ (Nat.card Lˣ / Nat.card Kˣ)
    have hh : orderOf h = r ^ exponentAt r (Nat.card Kˣ) := by
      dsimp only [h]
      rw [← norm_power (K := K), orderOf_injective _ includeUnits_injective,
        exponentAt_eq hr Nat.card_pos.ne']
      exact primary_image_order _ (FiniteField.unitsMap_norm_surjective K L) hr
        (primaryUnit_order b rfl hr hd')
    have hy : (includeUnits K L y) ^ (r ^ exponentAt r (Nat.card Kˣ)) = 1 := by
      dsimp only [y]
      rw [← map_pow, ← pow_mul, complement_mul hr Nat.card_pos.ne',
        pow_card_eq_one', map_one]
    have hc := (digitLog_correct hr.pos _ h (includeUnits K L y) hh hy).2
    apply includeUnits_injective (L := L)
    dsimp only
    rw [map_pow, map_pow, norm_power]
    exact hc
  next hd =>
    have he : exponentAt r (Nat.card Kˣ) = 0 := by
      rw [exponentAt_eq hr Nat.card_pos.ne']
      exact Nat.eq_zero_of_not_pos (fun h => hd ((hr.dvd_iff_one_le_factorization
        Nat.card_pos.ne').mpr h))
    rw [map_one, complementAt, he, pow_zero, Nat.div_one, pow_card_eq_one']

/-- `m` is the relative degree, `N` and `M` are the base and top unit group sizes. -/
def normPreimage (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] (vects : Fin e → L)
    (m N M : ℕ) (v : Kˣ) : Lˣ :=
  (merge m N (includeUnits K L v) (liftPrime p vects N M v) (relevant m)).2

theorem normPreimage_correct {m N M : ℕ} (hm : m = finrank K L)
    (hN : N = Nat.card Kˣ) (hM : M = Nat.card Lˣ) (v : Kˣ) :
    Units.map (Algebra.norm K) (normPreimage p b m N M v) = v := by
  exact merge_lifts (hm ▸ finrank_pos.ne') (hN ▸ Nat.card_pos.ne') _ _ v _
    (hm ▸ norm_scalar v) (fun _ hr _ => liftPrime_correct b v hr hN hM)

theorem normPreimage_degrees [Algebra (ZMod p) K] (v : Kˣ) :
    Algebra.norm K (normPreimage p b (finrank K L)
      (p ^ finrank (ZMod p) K - 1) (p ^ e - 1) v : L) = (v : K) := by
  have he : finrank (ZMod p) L = e := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hn : p ^ finrank (ZMod p) K - 1 = Nat.card Kˣ := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := ZMod p) (V := K), Nat.card_zmod]
  have hM : p ^ e - 1 = Nat.card Lˣ := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), Nat.card_zmod, he]
  exact congrArg Units.val (normPreimage_correct b rfl hn hM v)

end GI.FiniteAlgebra
