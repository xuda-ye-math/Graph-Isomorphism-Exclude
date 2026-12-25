module

public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitAction
public import GITheory.Group.Height.Outer.Geck.Bruhat.Ambient

@[expose] public section

/-!
# The split rank-one and generation relations

The two signs of the simple root groups give the defining generators.
A nonidentity negative simple element has a nonzero parameter, to
which the matrix rank-one identity applies. Only commutator support
remains to obtain the full system of relations.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K]

theorem split_positive (i : b.support) (a : K) : positive i a ∈ (splitDatum b K).X i :=
  (Frame.simple_root i false _).mpr ⟨a,rfl⟩

theorem split_negative (i : b.support) (a : K) :
    negative i a ∈ (splitDatum b K).X (P.reflectionPerm i i) :=
  (Frame.simple_root i true _).mpr ⟨a,rfl⟩

theorem split_rank_one (i : b.support) (x : Rep b K)
    (hx : x ∈ (splitDatum b K).X (P.reflectionPerm i i)) (he : x ≠ 1) :
    ∃ a ∈ (splitDatum b K).X i, ∃ h ∈ diagonal b K, ∃ t ∈ (splitDatum b K).X i,
      x = a * weyl i 1 * h * t := by
  obtain ⟨a,ha⟩ := (Frame.simple_root i true x).mp hx
  change negative i a = x at ha
  subst x
  have hn : a ≠ 0 := fun h => he (h ▸ negative_zero i)
  exact ⟨_,split_positive i a⁻¹,_,torus_mem_diagonal i (-(Units.mk0 a hn)),_,
    split_positive i a⁻¹,rank_one i hn⟩

variable (b K)

theorem split_generated :
    Subgroup.closure {x : Rep b K | ∃ i : (splitDatum b K).simple,
      x ∈ (splitDatum b K).X i ∨ x ∈ (splitDatum b K).X ((splitDatum b K).neg i)} = group b K := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro x ⟨i,hx|hx⟩
    · exact split_X_le b K i hx
    exact split_X_le b K ((splitDatum b K).neg i) hx
  rintro _ ⟨i,a,rfl|rfl⟩
  · exact Subgroup.subset_closure ⟨i,Or.inl (split_positive i a)⟩
  exact Subgroup.subset_closure ⟨i,Or.inr (split_negative i a)⟩

theorem split_laws (support : ∀ (i : b.support) (j : ι), b.IsPos j → j ≠ i.val →
    ⁅(frame b K i).root,(frame b K j).root⁆ ≤ (splitDatum b K).rest i) :
    (splitDatum b K).Laws where
  involutive := (split_action b K).involutive
  sign := (split_action b K).sign
  simple_pos i := Base.isPos_of_mem_support i.property
  H_le := (split_action b K).H_le
  kernel := (split_action b K).kernel
  perm_neg := (split_action b K).perm_neg
  action := (split_action b K).action
  stabilizer := (split_action b K).stabilizer
  flip i := DFunLike.congr_fun (split_reflection b K i) i.val
  preserve i j hp hn := by
    rw [split_reflection b K i]
    exact isPos_reflect i hp hn
  support := support
  rank_one := split_rank_one

theorem split_cells (support : ∀ (i : b.support) (j : ι), b.IsPos j → j ≠ i.val →
    ⁅(frame b K i).root,(frame b K j).root⁆ ≤ (splitDatum b K).rest i)
    (g : Rep b K) (hg : g ∈ group b K) :
    ∃ u ∈ (splitDatum b K).U, ∃ n ∈ monomial b K, ∃ v ∈ (splitDatum b K).U, g = u*n*v := by
  let D := splitDatum b K
  have hn := split_N_le b K
  have hx := split_X_le b K
  obtain ⟨u,hu,n,hn',v,hv,he⟩ := (D.restrict (group b K) hn).cells
    (D.restrict_laws (split_laws b K support) _ hn hx)
    (D.restrict_generated _ hn hx (split_generated b K)) ⟨g,hg⟩
  rw [D.restrict_U _ hn hx] at hu hv
  exact ⟨u.val,hu,n.val,hn',v.val,hv,congrArg Subtype.val he⟩

end GI.Geck.Bruhat
end
