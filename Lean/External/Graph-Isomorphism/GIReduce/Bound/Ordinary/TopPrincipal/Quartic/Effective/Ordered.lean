module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intrinsic
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Plane
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Embedding

@[expose] public section

/-!
# Numbering an elementary slot by the returned line projectors

A spanning family of normalized lifts and the scalar data for an
elementary chief section suffice. The splitting program returns a
duplicate-free list. Its order fixes the row numbering. A line basis
only appears in the proof that the matrices have the intended meaning.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame

private theorem order_of_range {J Y : Type} (f : J → Y)
    (hinj : Function.Injective f) (l : List Y) (hd : l.Nodup)
    (hh : ∀ y, y ∈ l ↔ ∃ j, y = f j) :
    ∃ e : Fin l.length ≃ J, ∀ i, l.get i = f (e i) := by
  have h : ∀ i, ∃ j, l.get i = f j := fun i => (hh _).mp (List.get_mem _ _)
  choose g hg using h
  have hi : Function.Injective g := by
    intro i j he
    exact hd.get_inj_iff.mp (by rw [hg,hg,he])
  have hs : Function.Surjective g := by
    intro j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((hh (f j)).mpr ⟨j,rfl⟩)
    exact ⟨i,hinj ((hg i).symm.trans hi)⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩,hg⟩

private theorem diagonal_inj {F U J : Type} [Field F] [AddCommGroup U] [Module F U]
    (b : Basis J F U) :
    Function.Injective (fun i => Units.matrix b i i) := by
  classical
  intro i j he
  by_contra h
  have ha := DFunLike.congr_fun he (b i)
  rw [Units.on_basis,Units.on_basis,ite_eq_left rfl,ite_eq_right h] at ha
  exact b.ne_zero i ha

open GI.ChiefStep Isotropic

variable {K G U X R : Type} [Field K] [Finite K] [Group G]
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {L H : Subgroup G} [L.Normal] [H.Normal] [Fintype (sectionGroup L H)]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}
    (A : ChiefSection.Action ρ L H f) (h : ChiefStep L H)
    {r : ℕ} [Fact r.Prime] (B : Isotropic.Chief A.τ r)
    [Fintype R] [DecidableEq R] (a : Basis R K X) (M : sectionGroup L H → Matrix R R K)
    (hM : ∀ i, M i = LinearMap.toMatrixAlgEquiv a (Isotropic.lift A.τ i))
    (xs : List (sectionGroup L H)) (hx : Listing xs) (rs : List R) (hs : Listing rs)
    [DecidableEq K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (fields : Coordinates (ZMod p) K)

omit [DecidableEq K] in
include B h hM hx hs in
theorem chief_product :
    rowSpan K ((xs ×ˢ xs).map (item (family rs r M))) = ⊤ ∧
    (Set.range (family rs r M)).Pairwise Commute ∧
    ∃ D : LineBasis (projectiveFour A.σ), ∃ _ : DecidableEq D.I,
      algebra (family rs r M) = (diagonal (fourBasis a) D.b).range := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  have : Nontrivial X := B.nontrivial
  have input : ∀ i, M i = LinearMap.toMatrixAlgEquiv a (B.basis i) := by
    intro i
    rw [B.basis_apply]
    exact hM i
  have hc : ∀ i j, ∃ c : K, Isotropic.Rel (B.basis i) (B.basis j) (B.basis i) c := by
    intro i j
    rw [B.basis_apply,B.basis_apply]
    exact B.rel i j
  have hr : ∀ i, ∃ c : Kˣ, B.basis i ^ r = (c : K) • (1 : End K X) := by
    intro i
    rw [B.basis_apply]
    exact B.scalar_pow i
  have hp : ∀ w : Profile, r ∣ w.dot w → ∀ i,
      w.op (B.basis i) ^ (Nat.card K - 1) = 1 := by
    intro w hw i
    rw [B.basis_apply]
    exact profile_split A h B w hw i
  have hn : ∀ g i, ∃ (j : sectionGroup L H) (c : K),
      Isotropic.Rel (B.basis i) (A.σ.act g).toLinearMap (B.basis j) c := by
    intro g i
    obtain ⟨j,c,hj⟩ :=
      reverse_normalization A.σ (ChiefSection.conjugation L H) A.normalized g i
    exact ⟨j,c,by rw [B.basis_apply,B.basis_apply]; exact hj⟩
  have hi := plane_input B.basis r hc hr hp a M input xs hx rs hs
  exact ⟨hi.1,hi.2,plane_range B.basis r hc hr hp a M input rs hs A.σ hn⟩

include B h hM hx hs in
/-- In the native field an individual lift can fail to split. The chief
step forces the two isotropic profiles to split. The returned bijection
uses the order of the computed projectors and requires no line oracle. -/
theorem ordered_plane :
    ∃ (span : rowSpan K ((xs ×ˢ xs).map (item (family rs r M))) = ⊤)
      (comm : (Set.range (family rs r M)).Pairwise Commute),
    let q := split (family rs r M) (xs ×ˢ xs) ((rs ×ˢ rs) ×ˢ (rs ×ˢ rs))
      hs.prod.prod span fields comm
    let ans := q.run RowProgram.service
    ans.Nodup ∧
    (∃ (D : LineBasis (projectiveFour A.σ)) (e : Fin ans.length ≃ D.I),
      ∀ i, ans.get i = LinearMap.toMatrixAlgEquiv (fourBasis a)
        (Units.matrix D.b (e i) (e i))) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (finrank K X ^ 4 * fields.gens.length) (finrank K X ^ 8 * fields.tests.length) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  have : Nontrivial X := B.nontrivial
  obtain ⟨sp,comm,D,_,he⟩ := chief_product A h B a M hM xs hx rs hs
  obtain ⟨hd,hex,cost⟩ :=
    split_spec _ _ _ hs.prod.prod sp fields comm (fourBasis a) D.b he
  rw [hx.prod.length,hs.prod.prod.length,number B.basis,← finrank_eq_card_basis (fourBasis a),
    FourthPower.dimension,← pow_mul] at cost
  refine ⟨sp,comm,hd,⟨D,?_⟩,cost⟩
  exact order_of_range _
    ((LinearMap.toMatrixAlgEquiv (fourBasis a)).injective.comp (diagonal_inj D.b)) _ hd hex

variable {Y : Type} [Fintype Y] [DecidableEq Y]
    (Q : sectionGroup L H × sectionGroup L H → Matrix Y Y K)
    (D : Embedding (family rs r M) Q) (ys : List Y) (hy : Listing ys)

include B h hM hx hs D in
/-- Run the split in the ambient space. The input matrices need only
be nonzero scalar multiples of the images of the operators in the slot.
The row count is unchanged even when the images have higher rank. -/
theorem ordered_ambient :
    ∃ (span : rowSpan K ((xs ×ˢ xs).map (item Q)) = ⊤)
      (comm : (Set.range Q).Pairwise Commute),
    let q := split Q (xs ×ˢ xs) ys hy span fields comm
    let ans := q.run RowProgram.service
    ans.Nodup ∧
    (∃ (W : LineBasis (projectiveFour A.σ)) (e : Fin ans.length ≃ W.I),
      ∀ i, ans.get i = D.map (LinearMap.toMatrixAlgEquiv (fourBasis a)
        (Units.matrix W.b (e i) (e i)))) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      ((xs ×ˢ xs).length * fields.gens.length) (ys.length ^ 2 * fields.tests.length) := by
  obtain ⟨sp,hc,W,_,he⟩ := chief_product A h B a M hM xs hx rs hs
  let E := coordinates (fourBasis a) W.b (family rs r M) he
  obtain ⟨nd,ha,cost⟩ := D.ambient fields E (xs ×ˢ xs) ys hy sp hc
  refine ⟨D.span sp,D.commute hc,nd,⟨W,?_⟩,cost⟩
  refine order_of_range _ (D.injective.comp
    ((LinearMap.toMatrixAlgEquiv (fourBasis a)).injective.comp (diagonal_inj W.b))) _ nd ?_
  intro y
  simpa only [E,coordinates_apply,single,Function.comp_apply] using ha y

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
