module

public import GITheory.Group.Services.Factors
public import Mathlib.GroupTheory.IsSubnormal

@[expose] public section

/-!
# Subnormal subgroups of nonabelian chief factors

Every subnormal subgroup of a direct power of a nonabelian simple
group is a product of coordinate factors, hence perfect. Indeed a
conjugation on a normal product can be realized by an element of the
product itself, by keeping only its active coordinates.
-/

namespace GI

namespace Simple

variable {ι T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] [Finite ι]

theorem normal_of_subnormal {D : Subgroup (ι → T)} (hd : D.IsSubnormal) :
    D.Normal := by
  classical
  induction hd with
  | top => infer_instance
  | step D E hle _ hn ih =>
    constructor
    intro x hx g
    let a : ι → T := fun i => if factor T i ≤ E then g i else 1
    have ha : a ∈ E := by
      rw [normal_product E]
      exact fun i hi => ite_eq_right hi
    have hconj : a * x * a⁻¹ ∈ D :=
      hn.conj_mem ⟨x, hle hx⟩ hx ⟨a, ha⟩
    have he : a * x * a⁻¹ = g * x * g⁻¹ := by
      funext i
      by_cases hi : factor T i ≤ E
      · simp [a, hi]
      · have hxi : x i = 1 := by_contra fun h => hi (factor_le_of_nontrivial E (hle hx) h)
        simp [hxi]
    rwa [← he]

theorem subnormal_product {D : Subgroup (ι → T)} (hd : D.IsSubnormal) :
    D = supported {i | factor T i ≤ D} := by
  have := normal_of_subnormal hd
  exact normal_product D

theorem subnormal_perfect {D : Subgroup (ι → T)} (hd : D.IsSubnormal) :
    Group.IsPerfect D := by
  apply Subgroup.isPerfect_iff.mpr
  refine le_antisymm (Subgroup.commutator_le_self D) ?_
  refine (subnormal_product hd).le.trans (supported_le _ _ (Set.toFinite _) ?_)
  intro i hi
  have : Group.IsPerfect (factor T i) := Group.IsPerfect.ofSurjective
    (f := (factorEquiv T i).symm.toMonoidHom) (factorEquiv T i).symm.surjective
  exact Subgroup.commutator_eq_self.symm.le.trans (Subgroup.commutator_mono hi hi)

end Simple

variable {G : Type*} [Group G] [Finite G]

theorem MinimalNormal.perfect_subnormal {M : Subgroup G} [M.Normal]
    (h : MinimalNormal M) (hna : ¬ IsMulCommutative M)
    {D : Subgroup G} (hd : D.IsSubnormal) (hle : D ≤ M) : Group.IsPerfect D := by
  obtain ⟨T, _, _, _, _, ι, _, _, ⟨e⟩⟩ := h.power hna
  let L := D.subgroupOf M
  have hs : L.IsSubnormal := hd.subgroupOf
  have : Group.IsPerfect (L.map (e : M →* (ι → T))) :=
    Simple.subnormal_perfect (hs.map (f := e.toMonoidHom) e.surjective)
  let f := (e.subgroupMap L).symm.trans (Subgroup.subgroupOfEquivOfLe hle)
  exact Group.IsPerfect.ofSurjective (f := f.toMonoidHom) f.surjective

theorem ChiefStep.perfect_image {B U : Subgroup G} [B.Normal] [hu : U.Normal]
    (h : ChiefStep B U) (hna : ¬ IsMulCommutative (sectionGroup B U))
    {K : Subgroup G} (hk : K.IsSubnormal) : Group.IsPerfect (sectionGroup B (K ⊓ U)) := by
  have := section_normal (B := B) (U := U)
  exact h.section_minimal.perfect_subnormal hna (hk.inf hu.isSubnormal).quotient
    (Subgroup.map_mono inf_le_right)

end GI
