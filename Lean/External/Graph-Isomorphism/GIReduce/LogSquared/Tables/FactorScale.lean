module

public import GIReduce.LogSquared.Tables.FactorRate
public import GITheory.FPT.Estimates
public import GITheory.Table.Fixed.SmallSimple

@[expose] public section

/-!
# The cost scale for the listed row image

The degree of the simple section controls the list size. Its order
never enters the polynomial bound for the number of short requests.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (hg : GammaHat d L) (rels : List G) (hr : listGroup rels = μ.ker)
variable (ρ : RightAction G (Fin n)) (N : Node ρ.toPerm.range)
variable {E : ℕ} (hf : μ.ker ≤ ρ.toPerm.ker)
    (i : Fin n) (ht : (onRows ρ N).Transitive)
    (C : Refinement (onRows ρ N) i B E)
variable [N.group.Normal] [IsSimpleGroup N.group] [Group.IsPerfect N.group] (main : CFSG)

noncomputable def imagePower : ℕ := max 9 (max 17408 ((2 * CFSG.rootExponent)^2))

include hf hg in
omit [N.group.Normal] [Group.IsPerfect N.group] in
theorem simple_degree : EmbedsSym d N.group := by
  have hs : IsSection L ρ.toPerm.range := by
    apply IsSection.of_ker_le μ _ ρ.toPerm.rangeRestrict_surjective
    rw [MonoidHom.ker_rangeRestrict]
    exact hf
  exact ((hg.section_of hs).subgroup N.group).simple

include hf hg main in
omit [N.group.Normal] in
theorem simple_size (ha : ¬ Simple.NaturalAlternating N.group) :
    Nat.card N.group ≤ (Scales.mk d).P ^ imagePower := by
  have hd := simple_degree hg ρ N hf
  unfold imagePower
  by_cases hp : Simple.ProjectiveLinear.{0,0} N.group
  · exact (hp.small hd).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (le_max_left _ _))
  exact (main.aut.order N.group hd ha hp).trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (le_max_right _ _))

include hf hg main ht i in
theorem lists_size (ha : ¬ Simple.NaturalAlternating N.group) :
    let u := n^(CFSG.Scale.outerPower+1) * (Scales.mk d).P^imagePower
    (imageList R ρ).elements.length ≤ u ∧ (partList R ρ N).elements.length ≤ u := by
  have h := (image_bound ρ N i ht main).trans
    (Nat.mul_le_mul_left _ (simple_size hg ρ N hf main ha))
  exact ⟨(image_length R ρ).le.trans h,(part_length R ρ N).trans h⟩

end GI.LogSquared.Star
