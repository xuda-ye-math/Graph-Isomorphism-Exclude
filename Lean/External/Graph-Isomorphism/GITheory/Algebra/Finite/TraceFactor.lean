module

public import GITheory.Algebra.Finite.TraceTest

@[expose] public section

/-!
# A bounded list of gcd tests for reducible polynomials

For a proper irreducible divisor `g` of `f`, the quotient map from
`K[X]/f` onto `K[X]/g` is noninjective. Applying the trace test gives a
basis monomial whose trace polynomial minus one prime-field scalar is zero
modulo `g` but nonzero modulo `f`. Its gcd with `f` is proper. The proof uses
`g` to certify completeness. The tests themselves need no known factors.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module Polynomial

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def traceMod (p : ℕ) (f w : K[X]) : ℕ → K[X]
  | 0 => 0
  | k + 1 => (w + (traceMod p f w k) ^ p) % f

theorem traceMod_small (p : ℕ) {f : K[X]} (hf : f.natDegree ≠ 0) (w : K[X]) (k : ℕ) :
    (traceMod p f w k).natDegree < f.natDegree := by
  cases k with
  | zero => rw [traceMod, natDegree_zero]; exact Nat.pos_of_ne_zero hf
  | succ k => rw [traceMod]; exact natDegree_mod_lt _ hf

theorem traceMod_mk {f g : K[X]} (h : g ∣ f) (w : K[X]) (k : ℕ) :
    AdjoinRoot.mk g (traceMod p f w k) = traceSum p (AdjoinRoot g) k (AdjoinRoot.mk g w) := by
  induction k with
  | zero => rw [traceMod, map_zero, traceSum_zero]
  | succ k ih =>
    rw [traceMod, EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul,
      AdjoinRoot.mk_eq_zero.mpr h, zero_mul, sub_zero, map_add, map_pow, ih, traceSum_succ]

def traceTest (f w : K[X]) (k : ℕ) (c : ZMod p) : K[X] :=
  traceMod p f w k - C (algebraMap (ZMod p) K c)

theorem traceTest_dvd_iff {f g : K[X]} (h : g ∣ f) (w : K[X]) (k : ℕ) (c : ZMod p) :
    g ∣ traceTest f w k c ↔
      traceSum p (AdjoinRoot g) k (AdjoinRoot.mk g w) = algebraMap (ZMod p) (AdjoinRoot g) c := by
  rw [← AdjoinRoot.mk_eq_zero, traceTest, map_sub, traceMod_mk h, AdjoinRoot.mk_C,
    sub_eq_zero, IsScalarTower.algebraMap_apply (ZMod p) K (AdjoinRoot g), AdjoinRoot.algebraMap_eq]

theorem proper_quotient {f g : K[X]} (h : g ∣ f) :
    ∃ π : AdjoinRoot f →ₐ[ZMod p] AdjoinRoot g, Function.Surjective π ∧
      ∀ w : K[X], π (AdjoinRoot.mk f w) = AdjoinRoot.mk g w := by
  let i := IsScalarTower.toAlgHom (ZMod p) K (AdjoinRoot g)
  have he (w : K[X]) : eval₂ i.toRingHom (AdjoinRoot.root g) w = AdjoinRoot.mk g w :=
    AdjoinRoot.aeval_eq w
  let π := AdjoinRoot.liftAlgHom f i (AdjoinRoot.root g)
    ((he f).trans (AdjoinRoot.mk_eq_zero.mpr h))
  have hh (w : K[X]) : π (AdjoinRoot.mk f w) = AdjoinRoot.mk g w :=
    (AdjoinRoot.liftAlgHom_mk _ _ _ _ _).trans (he w)
  refine ⟨π, ?_, hh⟩
  intro x
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨_, hh w⟩

variable [Finite K] {e : ℕ}

theorem exists_traceTest (b : Basis (Fin e) (ZMod p) K) {f : K[X]}
    (hf : 0 < f.natDegree) (hred : ¬Irreducible f) :
    ∃ (i : Fin e) (j : Fin f.natDegree) (k : Fin (e*f.natDegree)) (c : ZMod p) (g : K[X]),
      g ∣ f ∧ 0 < g.natDegree ∧ g ∣ traceTest f (C (b i) * X ^ j.val) k.val c ∧
        ¬f ∣ traceTest f (C (b i) * X ^ j.val) k.val c := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨g, hg, hi, hgf⟩ :=
    exists_monic_irreducible_factor f (not_isUnit_of_natDegree_pos _ hf)
  have hlt : g.natDegree < f.natDegree := lt_of_not_ge fun h =>
    hred ((associated_of_dvd_of_natDegree_le hgf hf0 h).irreducible hi)
  let : Fact (Irreducible g) := ⟨hi⟩
  let := hg.finite_adjoinRoot
  let : Finite (AdjoinRoot g) := Module.finite_of_finite K
  obtain ⟨π, hs, he⟩ := proper_quotient (p := p) hgf
  have hn : AdjoinRoot.mk f g ≠ 0 := fun h =>
    hlt.not_ge (natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) hi.ne_zero)
  have hk : π (AdjoinRoot.mk f g) = 0 := (he g).trans AdjoinRoot.mk_self
  let pb := AdjoinRoot.powerBasis hf0
  obtain ⟨⟨i,j⟩, hm⟩ := traceSum_detects_quotient π hs hn hk (b.smulTower pb.basis)
  let w := C (b i) * X ^ j.val
  have hw : (b.smulTower pb.basis) (i, j) = AdjoinRoot.mk f w := by
    rw [Basis.smulTower_apply, PowerBasis.basis_eq_pow, Algebra.smul_def]
    dsimp only [w, pb]
    rw [AdjoinRoot.powerBasis_gen, map_mul, AdjoinRoot.mk_C, map_pow,
      AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  rw [hw, he] at hm
  let k := finrank (ZMod p) (AdjoinRoot g)
  have he' : finrank (ZMod p) K = e := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hk' : k < e * f.natDegree := by
    dsimp only [k]
    rw [← finrank_mul_finrank (ZMod p) K, (show finrank K (AdjoinRoot g) = g.natDegree from finrank_quotient_span_eq_natDegree), he']
    exact Nat.mul_lt_mul_of_pos_left hlt (he' ▸ finrank_pos)
  let c := Algebra.trace (ZMod p) (AdjoinRoot g) (AdjoinRoot.mk g w)
  have hj : j.val < f.natDegree := by rw [← AdjoinRoot.powerBasis_dim hf0]; exact j.isLt
  refine ⟨i, ⟨j.val, hj⟩, ⟨k, hk'⟩, c, g, hgf, hi.natDegree_pos,
    (traceTest_dvd_iff hgf w k c).mpr (traceSum_field _), ?_⟩
  exact fun h => hm ((traceTest_dvd_iff (dvd_refl f) w k c).mp h)

end GI.FiniteAlgebra
