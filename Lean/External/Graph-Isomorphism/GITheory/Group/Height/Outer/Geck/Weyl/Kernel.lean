module

public import GITheory.Group.Height.Outer.Geck.Weyl.Cartan

@[expose] public section

/-!
# The diagonal kernel of the Weyl action

The integral coroot coordinates detect the Cartan entries even when
the Cartan matrix is singular over the coefficient field. On the
other rows, the weight action alone forces diagonal behavior.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {g : Rep b K}

theorem Coloring.acts (s : Coloring b) (g : monomial b K) : s.Acts (weylHom b K g) g.val := by
  have he : ∃ w : P.weylGroup, Moves w g.val ∧ s.Acts w g.val := by
    refine monomial_induction (p := fun a => ∃ w : P.weylGroup, Moves w a ∧ s.Acts w a)
      (fun i c => ⟨_,torus_moves i c,s.acts_torus i c⟩)
      (fun i => ⟨_,weyl_moves i 1,s.acts_weyl i 1⟩) ⟨_,Moves.one,s.acts_one⟩ ?_ ?_ g.property
    · rintro _ _ ⟨_,hm,ha⟩ ⟨_,hn,hb⟩
      exact ⟨_,hm.mul hn,ha.mul hb⟩
    · rintro _ ⟨_,hm,ha⟩
      exact ⟨_,hm.inv,ha.inv⟩
  obtain ⟨w,hm,ha⟩ := he
  rw [(moves_of_mem g).unique hm]
  exact ha

theorem diagonal_left (s : Coloring b) (hg : g ∈ diagonal b K)
    (x : Index b → K) (j : b.support) : g x (.inl j) = x (.inl j) := by
  let a : monomial b K := ⟨g,hg.1⟩
  have he := s.acts a 1 x j
  rw [(mem_diagonal_iff a).mp hg,one_mul,s.entry_one,s.entry_one] at he
  exact mul_left_cancel₀ (s.nonzero K j) he

theorem diagonal_right (hg : g ∈ diagonal b K) (x : Index b → K) (k : ι) :
    g x (.inr k) = matrix g (.inr k) (.inr k) * x (.inr k) := by
  rw [← matrix_mulVec g,Matrix.mulVec_apply,dotProduct,Finset.sum_eq_single (.inr k)]
  · rfl
  · intro j _ hj
    suffices matrix g (.inr k) j = 0 by rw [Matrix.row_apply,this,zero_mul]
    by_contra he
    have h := hg.2 _ _ he
    rw [one_smul,weight_inr] at h
    cases j with
    | inl j => exact P.ne_zero k h
    | inr j => exact hj (congrArg Sum.inr (P.root.injective h.symm))
  · simp

theorem diagonal_nonzero (hg : g ∈ diagonal b K) (k : ι) :
    matrix g (.inr k) (.inr k) ≠ 0 := by
  obtain ⟨x,hx⟩ := g.surjective (fun _ => 1)
  have h := diagonal_right hg x k
  rw [hx] at h
  exact left_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)

theorem diagonal_matrix (s : Coloring b) (hg : g ∈ diagonal b K) :
    matrix g = Matrix.diagonal (Matrix.diag (matrix g)) := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.diag_apply]
  rw [Matrix.diagonal_apply_ne _ he,matrix_apply]
  cases i with
  | inl i => simp [diagonal_left s hg,he]
  | inr i => rw [diagonal_right hg,Pi.single_eq_of_ne he,mul_zero]

theorem diagonal_abelian (s : Coloring b) (K : Type*) [Field K] :
    IsMulCommutative (diagonal b K) := by
  apply isMulCommutative_iff.mpr
  intro a d
  apply Subtype.ext
  apply matrix_injective
  change matrix (a.val * d.val) = matrix (d.val * a.val)
  rw [matrix_mul,matrix_mul,diagonal_matrix s a.property,diagonal_matrix s d.property]
  exact Matrix.commute_diagonal _ _

end GI.Geck.Bruhat
