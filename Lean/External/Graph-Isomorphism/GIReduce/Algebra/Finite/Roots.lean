module

public import GIReduce.Algebra.Finite.Factor

@[expose] public section

/-!
# Extracting roots and embeddings from the bounded factorization

All candidate lists below have at most the degree of the polynomial many
entries. The multiplicative-group searches use only polynomials of the
specified prime degree. They never enumerate a whole extension field.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [Finite K] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] {e : ℕ}

def rootCandidates (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (b : Fin e → K)
    (f : K[X]) : List K :=
  (factor p b f).factors.map fun g => -g.coeff 0

variable (b : Basis (Fin e) (ZMod p) K)

theorem rootCandidates_length (f : K[X]) : (rootCandidates p b f).length ≤ f.natDegree := by
  rw [rootCandidates, List.length_map]
  exact (factor_valid b f).2.2.1

theorem root_mem_candidates {f : K[X]} (hf : f ≠ 0) {x : K} (hx : f.eval x = 0) :
    x ∈ rootCandidates p b f := by
  obtain ⟨he, hi, _⟩ := factor_valid b f
  have hz := congrArg (eval x) he
  rw [hx, eval_mul, eval_C, eval_list_prod] at hz
  obtain ⟨g, hg, h⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp hz).resolve_left (leadingCoeff_ne_zero.mpr hf)))
  obtain ⟨hm, hir⟩ := hi g hg
  have ha := ((irreducible_X_sub_C x).dvd_irreducible_iff_associated hir).mp
    (dvd_iff_isRoot.mpr h)
  refine List.mem_map.mpr ⟨g, hg, ?_⟩
  rw [← eq_of_monic_of_associated (monic_X_sub_C x) hm ha]
  simp

def firstRoot (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K) (f : K[X]) :
    Option K :=
  if f = 0 then some 0 else (rootCandidates p v f).find? fun x => decide (f.eval x = 0)

omit [Finite K] in
theorem firstRoot_sound {f : K[X]} {x : K} (h : firstRoot p b f = some x) : f.eval x = 0 := by
  unfold firstRoot at h
  split at h
  next hz => rw [hz, eval_zero]
  next =>
    have he := List.find?_some h
    exact of_decide_eq_true he

theorem firstRoot_complete {f : K[X]} {x : K} (hx : f.eval x = 0) :
    (firstRoot p b f).isSome := by
  unfold firstRoot
  split
  · rfl
  next hf => exact List.find?_isSome.mpr ⟨x, root_mem_candidates b hf hx, decide_eq_true hx⟩

section Embeddings

variable {F D : Type*} [Field F] [Field D] [Algebra F D] [Algebra F K]
    (u : PowerBasis F D)

def embeddingRoot : Option K :=
  firstRoot p b ((minpoly F u.gen).map (algebraMap F K))

theorem embeddingRoot_iff : (embeddingRoot b u).isSome ↔ finrank F D ∣ finrank F K := by
  rw [← embedding_by_root K u]
  constructor
  · intro h
    refine ⟨(embeddingRoot b u).get h, ?_⟩
    rw [← eval_map_algebraMap]
    exact firstRoot_sound b (Option.some_get h).symm
  · rintro ⟨x, hx⟩
    exact firstRoot_complete b ((eval_map_algebraMap _ x).trans hx)

def buildEmbedding (h : finrank F D ∣ finrank F K) : D →ₐ[F] K :=
  let h' := (embeddingRoot_iff b u).mpr h
  u.lift ((embeddingRoot b u).get h')
    (by rw [← eval_map_algebraMap]; exact firstRoot_sound b (Option.some_get h').symm)

theorem buildEmbedding_gen (h : finrank F D ∣ finrank F K) :
    some (buildEmbedding b u h u.gen) = embeddingRoot b u := by
  rw [buildEmbedding, PowerBasis.lift_gen]
  exact Option.some_get _

end Embeddings

def asUnit (x : K) : Kˣ := if h : x = 0 then 1 else Units.mk0 x h

omit [Finite K] in
theorem asUnit_val (x : Kˣ) : asUnit (x : K) = x := by
  simp [asUnit, x.ne_zero]

def unitCandidates (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K) (r : ℕ)
    (x : Kˣ) : List Kˣ :=
  (rootCandidates p v (X ^ r - C (x : K))).map asUnit

theorem unitCandidates_length (r : ℕ) (x : Kˣ) : (unitCandidates p b r x).length ≤ r := by
  rw [unitCandidates, List.length_map]
  exact (rootCandidates_length b (X ^ r - C (x : K))).trans_eq (natDegree_X_pow_sub_C _)

theorem unit_mem_candidates {r : ℕ} (hr : r ≠ 0) {x y : Kˣ} (h : y ^ r = x) :
    y ∈ unitCandidates p b r x := by
  have hf : X ^ r - C (x : K) ≠ 0 := fun e => hr ((natDegree_X_pow_sub_C (x : K)).symm.trans
    ((congrArg natDegree e).trans natDegree_zero))
  refine List.mem_map.mpr ⟨(y : K), root_mem_candidates b hf ?_, asUnit_val y⟩
  rw [eval_sub, eval_pow, eval_X, eval_C, ← Units.val_pow_eq_pow_val, h, sub_self]

def unitRoot (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K) (r : ℕ)
    (x : Kˣ) : Option Kˣ :=
  (unitCandidates p v r x).find? fun y => decide (y ^ r = x)

omit [Finite K] in
theorem unitRoot_sound {r : ℕ} {x y : Kˣ} (h : unitRoot p b r x = some y) : y ^ r = x := by
  unfold unitRoot at h
  have := List.find?_some h
  exact of_decide_eq_true this

theorem unitRoot_none {r : ℕ} (hr : r ≠ 0) {x : Kˣ} (h : unitRoot p b r x = none) :
    ∀ y : Kˣ, y ^ r ≠ x := by
  intro y hy
  unfold unitRoot at h
  exact List.find?_eq_none.mp h y (unit_mem_candidates b hr hy) (decide_eq_true hy)

def primeUnit (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (v : Fin e → K) (r : ℕ) : Kˣ :=
  ((unitCandidates p v r 1).find? fun x => decide (x ^ r = 1 ∧ x ≠ 1)).getD 1

theorem primeUnit_order {r : ℕ} (hr : r.Prime) (hd : r ∣ Nat.card Kˣ) :
    orderOf (primeUnit p b r) = r := by
  let : Fact r.Prime := ⟨hr⟩
  let test := fun x : Kˣ => decide (x ^ r = 1 ∧ x ≠ 1)
  unfold primeUnit
  cases h : (unitCandidates p b r 1).find? test with
  | none =>
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r hd
    have h₁ : x ^ r = 1 := hx ▸ pow_orderOf_eq_one x
    have h₂ : x ≠ 1 := fun he => hr.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr he))
    exact (List.find?_eq_none.mp h x (unit_mem_candidates b hr.ne_zero h₁)
      (decide_eq_true ⟨h₁, h₂⟩)).elim
  | some x =>
    have hx : x ^ r = 1 ∧ x ≠ 1 := of_decide_eq_true (List.find?_some (p := test) h)
    exact orderOf_eq_prime hx.1 hx.2

end GI.FiniteAlgebra
