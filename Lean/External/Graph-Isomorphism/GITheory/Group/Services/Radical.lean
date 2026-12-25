module

public import GITheory.Group.Services.Chief

@[expose] public section

/-!
# The solvable radical from the nonabelian chief factors

Intersect the centralizers of the nonabelian chief factors, taking
full preimages in the ambient group. Every solvable normal subgroup
lies in this intersection. Conversely the intersections of the
computed subgroup with successive levels give abelian layers.
The proof works for every chosen chief series.
-/

namespace GI

variable {G : Type*} [Group G]

theorem MinimalNormal.abelian_of_solvable {M : Subgroup G} [M.Normal]
    (h : MinimalNormal M) [Group.IsSolvable M] : IsMulCommutative M := by
  have : Nontrivial M := M.nontrivial_iff_ne_bot.mpr h.nontrivial
  have he : (commutator M).map M.subtype = ⁅M, M⁆ := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.subtype_range]
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial M
  have hne : ⁅M, M⁆ ≠ M := by
    intro hm
    apply hlt.ne
    apply Subgroup.map_injective M.subtype_injective
    rw [he, hm, Subgroup.map_top, Subgroup.subtype_range]
  have hb := (h.minimal ⁅M, M⁆ inferInstance (Subgroup.commutator_le_left _ _)).resolve_right hne
  apply (commutator_eq_bot_iff M).mp
  apply Subgroup.map_injective M.subtype_injective
  rw [he, hb, Subgroup.map_bot]

theorem MinimalNormal.centralized_by_solvable {M : Subgroup G} [M.Normal]
    (h : MinimalNormal M) (hna : ¬ IsMulCommutative M)
    (K : Subgroup G) [K.Normal] [Group.IsSolvable K] :
    K ≤ Subgroup.centralizer (M : Set G) := by
  rcases h.inf_eq_bot_or_le (N := K) with he | hk
  · apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    rw [Subgroup.commutator_comm]
    exact bot_unique ((Subgroup.commutator_le_inf M K).trans he.le)
  · have : Group.IsSolvable M := Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective hk)
    exact False.elim (hna h.abelian_of_solvable)

namespace ChiefStep

/-- The centralizer in the quotient, pulled back to the whole group. -/
def centralizer (B U : Subgroup G) [B.Normal] : Subgroup G :=
  (Subgroup.centralizer (sectionGroup B U : Set (G ⧸ B))).comap (QuotientGroup.mk' B)

open scoped Classical in
/-- Abelian layers impose no condition. -/
noncomputable def condition (B U : Subgroup G) [B.Normal] : Subgroup G :=
  if IsMulCommutative (sectionGroup B U) then ⊤ else centralizer B U

variable {B U : Subgroup G} [B.Normal] [U.Normal]

instance condition_normal : (condition B U).Normal := by
  have := section_normal (B := B) (U := U)
  unfold condition
  split
  · infer_instance
  · unfold centralizer
    exact Subgroup.normal_comap _

theorem le_condition (h : ChiefStep B U) (K : Subgroup G) [hk : K.Normal]
    [Group.IsSolvable K] : K ≤ condition B U := by
  unfold condition
  split
  · exact le_top
  · rename_i hna
    let q := QuotientGroup.mk' B
    have := hk.map q (QuotientGroup.mk'_surjective B)
    have : Group.IsSolvable (K.map q) :=
      Group.isSolvable_of_surjective (q.subgroupMap_surjective K)
    apply Subgroup.map_le_iff_le_comap.mp
    exact h.section_minimal.centralized_by_solvable hna _

omit [U.Normal] in
theorem abelian_intersection (D : Subgroup G) (hd : D ≤ condition B U) :
    IsMulCommutative ((D ⊓ U).map (QuotientGroup.mk' B)) := by
  let q := QuotientGroup.mk' B
  have hle : (D ⊓ U).map q ≤ sectionGroup B U := Subgroup.map_mono inf_le_right
  apply isMulCommutative_iff.mpr
  intro a b
  apply Subtype.ext
  unfold condition at hd
  split at hd
  · rename_i hcomm
    exact congrArg (fun z : sectionGroup B U => z.val) ((isMulCommutative_iff.mp hcomm)
      ⟨a.val, hle a.property⟩ ⟨b.val, hle b.property⟩)
  · have hb : b.val ∈ Subgroup.centralizer (sectionGroup B U : Set (G ⧸ B)) :=
      (Subgroup.map_le_iff_le_comap.mpr (show D ⊓ U ≤ centralizer B U
        from inf_le_left.trans hd)) b.property
    exact Subgroup.mem_centralizer_iff.mp hb a.val (hle a.property)

theorem solvable_intersection (h : ChiefStep B U) (D : Subgroup G)
    (hd : D ≤ condition B U) [Group.IsSolvable (D ⊓ B : Subgroup G)] :
    Group.IsSolvable (D ⊓ U : Subgroup G) := by
  let q := QuotientGroup.mk' B
  have := abelian_intersection D hd
  let i := Subgroup.inclusion (show D ⊓ B ≤ D ⊓ U from inf_le_inf_left D h.strict.le)
  apply Group.isSolvable_of_ker_le_range i (q.subgroupMap (D ⊓ U))
  intro x hx
  have he : q x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  have hxB : x.val ∈ B := (QuotientGroup.eq_one_iff _).mp he
  exact ⟨⟨x.val, x.property.1, hxB⟩, rfl⟩

end ChiefStep

namespace ChiefSeries

variable {U : Subgroup G}

noncomputable def intersection : {U : Subgroup G} → ChiefSeries G U → Subgroup G
  | _, .bot => ⊤
  | _, @step _ _ B U _ _ c _ => c.intersection ⊓ ChiefStep.condition B U

instance intersection_normal (c : ChiefSeries G U) : c.intersection.Normal := by
  induction c with
  | bot => exact Subgroup.normal_top
  | step rest h ih => rw [intersection]; infer_instance

theorem le_intersection (c : ChiefSeries G U) (K : Subgroup G) [K.Normal]
    [Group.IsSolvable K] : K ≤ c.intersection := by
  induction c with
  | bot => exact le_top
  | step rest h ih => exact le_inf ih (h.le_condition K)

theorem solvable_inf (c : ChiefSeries G U) (D : Subgroup G) (hd : D ≤ c.intersection) :
    Group.IsSolvable (D ⊓ U : Subgroup G) := by
  induction c with
  | bot => rw [inf_bot_eq]; infer_instance
  | step rest h ih =>
    rw [intersection] at hd
    have := ih (hd.trans inf_le_left)
    exact h.solvable_intersection D (hd.trans inf_le_right)

instance intersection_solvable (c : ChiefSeries G ⊤) : Group.IsSolvable c.intersection := by
  have h := c.solvable_inf c.intersection le_rfl
  rwa [inf_top_eq] at h

theorem radical_iff (c : ChiefSeries G ⊤) (K : Subgroup G) [K.Normal] :
    Group.IsSolvable K ↔ K ≤ c.intersection := by
  refine ⟨fun _ => c.le_intersection K, fun h => ?_⟩
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)

theorem radical_independent (c d : ChiefSeries G ⊤) : c.intersection = d.intersection :=
  le_antisymm (d.le_intersection _) (c.le_intersection _)

end ChiefSeries

end GI
