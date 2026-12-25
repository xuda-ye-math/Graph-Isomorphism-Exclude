module

public import GITheory.Algebra.Finite.TraceFactor

@[expose] public section

/-!
# Deterministic factorization by trace tests

The only scalar loop runs over the prime field. Quotient rings, witnesses
of irreducibility, and abstract decompositions do not occur in the search.
Polynomial arithmetic is still the abstract Mathlib arithmetic. The counts
below concern candidates and recursion nodes, separately from bit costs.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module Polynomial

variable {K : Type*} [Field K] [DecidableEq K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
  {e : ℕ}

def trials (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (b : Fin e → K) (f : K[X]) :
    List K[X] :=
  let n := f.natDegree
  ((List.finRange e) ×ˢ ((List.finRange n) ×ˢ
    ((List.finRange (e*n)) ×ˢ List.finRange p))).map fun t =>
      EuclideanDomain.gcd f (traceTest f (C (b t.1) * X ^ t.2.1.val)
        t.2.2.1.val (t.2.2.2.val : ZMod p))

theorem trials_length (b : Fin e → K) (f : K[X]) :
    (trials p b f).length = p * (e * f.natDegree) ^ 2 := by
  simp only [trials, List.length_map, List.length_product, List.length_finRange, pow_two]
  ac_rfl

theorem trials_mem (b : Fin e → K) (f : K[X]) (i : Fin e) (j : Fin f.natDegree)
    (k : Fin (e * f.natDegree)) (c : ZMod p) :
    EuclideanDomain.gcd f (traceTest f (C (b i) * X ^ j.val) k.val c) ∈ trials p b f := by
  refine List.mem_map.mpr ⟨(i, j, k, ⟨c.val, c.val_lt⟩), ?_, ?_⟩
  · simp
  · simp

def properFactor (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (b : Fin e → K) (f : K[X]) :
    Option K[X] :=
  (trials p b f).find? fun g => decide (0 < g.natDegree ∧ g.natDegree < f.natDegree)

theorem properFactor_some (b : Fin e → K) {f g : K[X]} (h : properFactor p b f = some g) :
    g ∣ f ∧ 0 < g.natDegree ∧ g.natDegree < f.natDegree := by
  unfold properFactor at h
  have h₁ := List.find?_some h
  simp only [decide_eq_true_eq] at h₁
  refine ⟨?_, h₁⟩
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  exact EuclideanDomain.gcd_dvd_left _ _

variable [Finite K]

theorem properFactor_none (b : Basis (Fin e) (ZMod p) K) {f : K[X]}
    (hf : 0 < f.natDegree) (h : properFactor p b f = none) : Irreducible f := by
  by_contra hred
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨i, j, k, c, g, hgf, hgpos, hgt, hft⟩ := exists_traceTest b hf hred
  let t := traceTest f (C (b i) * X ^ j.val) k.val c
  let d := EuclideanDomain.gcd f t
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hd : 0 < d.natDegree := hgpos.trans_le <|
    natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hgf hgt) (ne_zero_of_dvd_ne_zero hf0 hdf)
  have hlt : d.natDegree < f.natDegree := lt_of_not_ge fun hle =>
    hft ((associated_of_dvd_of_natDegree_le hdf hf0 hle).dvd'.trans
      (EuclideanDomain.gcd_dvd_right _ _))
  unfold properFactor at h
  exact List.find?_eq_none.mp h d (trials_mem b f i j k c) (decide_eq_true ⟨hd, hlt⟩)

/-- `visits` counts actual nodes of the split tree. -/
structure Factorization (K : Type*) [Field K] where
  factors : List K[X]
  visits : ℕ

def singletonFactor (f : K[X]) : Factorization K :=
  ⟨[f * C f.leadingCoeff⁻¹], 1⟩

def appendFactors (u v : Factorization K) : Factorization K :=
  ⟨u.factors ++ v.factors, u.visits + v.visits + 1⟩

def splitAux (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (b : Fin e → K) :
    ℕ → K[X] → Factorization K
  | 0, f => singletonFactor f
  | n+1, f =>
    match properFactor p b f with
    | none => singletonFactor f
    | some g => appendFactors (splitAux p b n g) (splitAux p b n (f / g))

def factor (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (b : Fin e → K) (f : K[X]) :
    Factorization K :=
  if f.natDegree = 0 then ⟨[], 0⟩ else splitAux p b f.natDegree f

def ValidFactors (f : K[X]) (u : Factorization K) : Prop :=
  C f.leadingCoeff * u.factors.prod = f ∧
  (∀ g ∈ u.factors, g.Monic ∧ Irreducible g) ∧
  u.factors.length ≤ f.natDegree ∧ u.visits ≤ 2 * f.natDegree - 1

omit [Finite K] [DecidableEq K] in
theorem singleton_valid {f : K[X]} (hf : Irreducible f) : ValidFactors f (singletonFactor f) := by
  have hm := monic_mul_leadingCoeff_inv hf.ne_zero
  have ha := associated_of_dvd_of_natDegree_le (dvd_mul_right f (C f.leadingCoeff⁻¹))
    hm.ne_zero (natDegree_mul_C_le _ _)
  have hp := hf.natDegree_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [singletonFactor, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf.ne_zero),
      map_one, mul_one]
  · simpa [singletonFactor] using And.intro hm (ha.irreducible hf)
  · exact hp
  · change 1 ≤ 2 * f.natDegree - 1
    omega

omit [Finite K] [DecidableEq K] in
theorem append_valid {f g : K[X]} {u v : Factorization K}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hu : ValidFactors f u) (hv : ValidFactors g v) :
    ValidFactors (f*g) (appendFactors u v) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  obtain ⟨hu, hu', hu₁, hu₂⟩ := hu
  obtain ⟨hv, hv', hv₁, hv₂⟩ := hv
  simp only [ValidFactors, appendFactors, List.prod_append, List.mem_append, List.length_append,
    leadingCoeff_mul, map_mul, natDegree_mul hf0 hg0]
  refine ⟨?_, fun a ha => ha.elim (hu' a) (hv' a), by omega, by omega⟩
  rw [mul_mul_mul_comm, hu, hv]

theorem splitAux_valid (b : Basis (Fin e) (ZMod p) K) (n : ℕ) (f : K[X])
    (hf : 0 < f.natDegree) (hn : f.natDegree ≤ n) :
    ValidFactors f (splitAux p b n f) := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [splitAux]
    cases h : properFactor p b f with
    | none => exact singleton_valid (properFactor_none b hf h)
    | some g =>
      obtain ⟨hd, hg, hlt⟩ := properFactor_some _ h
      have hf0 : f ≠ 0 := by rintro rfl; simp at hf
      have hg0 := ne_zero_of_dvd_ne_zero hf0 hd
      have he := EuclideanDomain.mul_div_cancel' hg0 hd
      have hq0 : f / g ≠ 0 := right_ne_zero_of_mul (he ▸ hf0)
      have hdg : f.natDegree = g.natDegree + (f/g).natDegree :=
        (congrArg natDegree he.symm).trans (natDegree_mul hg0 hq0)
      have hv := append_valid hg (show 0 < (f/g).natDegree by omega)
        (ih g hg (by omega)) (ih (f/g) (by omega) (by omega))
      rw [he] at hv
      exact hv

theorem factor_valid (b : Basis (Fin e) (ZMod p) K) (f : K[X]) :
    ValidFactors f (factor p b f) := by
  unfold factor
  split
  next h =>
    have hc : C f.leadingCoeff = f := by
      rw [leadingCoeff, h]
      exact (eq_C_of_natDegree_eq_zero h).symm
    simp [ValidFactors, hc]
  next h => exact splitAux_valid b _ _ (Nat.pos_of_ne_zero h) le_rfl

end GI.FiniteAlgebra
