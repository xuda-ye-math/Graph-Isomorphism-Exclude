module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Products
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Lines
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intertwine

@[expose] public section

/-!
# Isotropic line projection from an ordinary matrix basis

The only matrix input consists of the original projective operators,
before the fourth power. Form the two profiles, tabulate their tensor
operators and split the resulting diagonal algebra over the prime field.
Only the isotropic operators need to split over the given field. The
individual projective lifts may have nonsplit eigenvalues. The row
solver bound counts its algebra requests after matrix formation.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module Isotropic GI.Vector.Affine.Frame GI.FiniteAlgebra

variable {F V I R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [Group G] [Finite F] [FiniteDimensional F V] [Nontrivial V] [Fintype I]
    (B : Basis I F (End F V)) (r : ℕ) [Fact r.Prime]
    (hc : ∀ i j, ∃ c : F, Rel (B i) (B j) (B i) c)
    (hr : ∀ i, ∃ c : Fˣ, B i ^ r = (c : F) • (1 : End F V))
    (hp : ∀ w : Profile, r ∣ w.dot w → ∀ i, w.op (B i) ^ (Nat.card F - 1) = 1)

include hc hr hp in
theorem operator_facts :
    let T := operators (plane r).1 (plane r).2 B
    LinearIndependent F T ∧ (∀ i j, Commute (T i) (T j)) ∧ ∀ i, T i ^ (Nat.card F - 1) = 1 := by
  let u := (plane r).1
  let v := (plane r).2
  obtain ⟨hu,hu',hv,hv',huu,hvv,huv⟩ := plane_spec r
  have commute {w z : Profile} (h : r ∣ w.dot z) (i j : I) :
      Commute (w.op (B i)) (z.op (B j)) := by
    obtain ⟨_,hc'⟩ := hc i j
    exact hc'.isotropic h (B.ne_zero j) (hr i)
  have hsplit (i : I × I) : operators u v B i ^ (Nat.card F - 1) = 1 := by
    rw [operators,(commute huv _ _).mul_pow,hp u huu,hp v hvv,one_mul]
  refine ⟨independent_operators u v hu hu' hv hv' B ?_,?_,hsplit⟩
  · have : Nontrivial (FourthPower.Space F V) := finrank_pos_iff.mp
      (by rw [FourthPower.dimension]; exact pow_pos finrank_pos _)
    exact fun i => (IsUnit.of_pow_eq_one (hsplit i)
      (Nat.sub_pos_of_lt Finite.one_lt_card).ne').ne_zero
  · rintro ⟨i,j⟩ ⟨k,l⟩
    exact ((commute huu i k).mul_right (commute huv i l)).mul_left
      ((commute huv k j).symm.mul_right (commute hvv j l))

variable [Fintype R] [DecidableEq R] (a : Basis R F V) (M : I → Matrix R R F)
    (hM : ∀ i, M i = LinearMap.toMatrixAlgEquiv a (B i))
    (xs : List I) (hx : Listing xs) (rs : List R) (hs : Listing rs)

include hc hr hp hM hx hs in
theorem plane_input :
    let A := family rs r M
    rowSpan F ((xs ×ˢ xs).map (item A)) = ⊤ ∧ (Set.range A).Pairwise Commute := by
  obtain ⟨hli,hcomm,hsplit⟩ := operator_facts B r hc hr hp
  have hf := family_matrix rs a hs r M B hM
  exact ⟨rows_span _ _ _ hf hli (number B) hcomm hsplit hx.prod,
    matrices_commute _ _ _ hf hcomm⟩

variable [DecidableEq F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (fields : Coordinates (ZMod p) F) (σ : ProjectiveRight F G V)
    (hn : ∀ g i, ∃ (j : I) (c : F), Rel (B i) (σ.act g).toLinearMap (B j) c)

omit [DecidableEq F] in
include hn hc hr hp hM hs in
theorem plane_range :
    ∃ L : LineBasis (projectiveFour σ), ∃ _ : DecidableEq L.I,
      algebra (family rs r M) = (diagonal (fourBasis a) L.b).range := by
  obtain ⟨hli,hcomm,hsplit⟩ := operator_facts B r hc hr hp
  have hf := family_matrix rs a hs r M B hM
  refine normalized_range _ (projectiveFour σ) hli (number B) hcomm hsplit ?_
    _ _ hf
  rintro g ⟨i,j⟩
  obtain ⟨k,_,hk⟩ := hn g i
  obtain ⟨l,_,hl⟩ := hn g j
  obtain ⟨c,hc'⟩ := hk.diagonal (plane r).1
  obtain ⟨d,hd'⟩ := hl.diagonal (plane r).2
  exact ⟨(k,l),c*d,fun v => DFunLike.congr_fun (hc'.mul hd') v⟩

include hn in
theorem plane_lines :
    let h := plane_input B r hc hr hp a M hM xs hx rs hs
    let q := split (family rs r M) (xs ×ˢ xs) ((rs ×ˢ rs) ×ˢ (rs ×ˢ rs)) hs.prod.prod h.1 fields h.2
    let ans := q.run RowProgram.service
    ans.Nodup ∧ (∃ L : LineBasis (projectiveFour σ), ∀ A, A ∈ ans ↔
      ∃ j, A = LinearMap.toMatrixAlgEquiv (fourBasis a) (Units.matrix L.b j j)) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (finrank F V ^ 4 * fields.gens.length) (finrank F V ^ 8 * fields.tests.length) := by
  obtain ⟨L,_,he⟩ := plane_range B r hc hr hp a M hM rs hs σ hn
  have h := plane_input B r hc hr hp a M hM xs hx rs hs
  obtain ⟨nd,ans,cost⟩ := split_spec _ _ _ hs.prod.prod h.1 fields h.2 (fourBasis a) L.b he
  refine ⟨nd,⟨L,ans⟩,?_⟩
  rw [hx.prod.length,hs.prod.prod.length,number B,← finrank_eq_card_basis (fourBasis a),
    FourthPower.dimension,← pow_mul] at cost
  exact cost

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
