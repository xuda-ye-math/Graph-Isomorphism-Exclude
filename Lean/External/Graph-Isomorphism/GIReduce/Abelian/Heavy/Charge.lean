module

public import GIReduce.Abelian.Heavy.Abelian
public import GIReduce.Abelian.Heavy.Simple
public import GIReduce.Abelian.Heavy.Nodes
public import GITheory.Group.Height.Subquotient

@[expose] public section

/-!
# Computing the mass of one section

The section scan only needs the lower and upper lists. An empty
simple projection list detects an abelian step. Otherwise the first
projection suffices to evaluate the mass of the whole section.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height GI.Height.Compute GI.Service GI.Vector.Affine.Search
  Subgroup Function ChiefStep

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (B U : Node G (Fintype.card X))

abbrev sectionMap := (QuotientGroup.mk' B.group).subgroupMap U.group

omit [DecidableEq X] in
theorem section_ker : (sectionMap B U).ker = B.group.subgroupOf U.group := by
  rw [sectionMap,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']

omit [DecidableEq X] in
theorem section_onto : Surjective (sectionMap B U) :=
  (QuotientGroup.mk' _).subgroupMap_surjective _

def size := D.order U.gens / D.order B.gens

omit [DecidableEq X] in
theorem size_mul [Finite G] (h : B.group ≤ U.group) :
    Nat.card U.group = Nat.card (sectionGroup B.group U.group) * Nat.card B.group := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (sectionMap B U).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (section_onto B U)).toEquiv,
    Nat.card_congr (intervalKernel h).toEquiv]

theorem size_eq [Finite G] (h : B.group ≤ U.group) :
    size D B U = Nat.card (sectionGroup B.group U.group) := by
  rw [size,D.order_eq,D.order_eq,U.generated,B.generated,size_mul B U h,
    Nat.mul_div_cancel _ Nat.card_pos]

include D in
omit [DecidableEq X] in
theorem size_dvd [Finite G] (h : B.group ≤ U.group) :
    Nat.card (sectionGroup B.group U.group) ∣ (Fintype.card X).factorial := by
  have hv := card_dvd_of_injective D.ρ.toPerm D.faithful
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := X)] at hv
  apply dvd_trans _ (U.group.card_subgroup_dvd_card.trans hv)
  rw [size_mul B U h]
  exact dvd_mul_right _ _

variable [DecidableEq G] (l : Layer B.group U.group)

def projections :=
  simpleMaps (D.restrict U.group) (full U) (generated U) (inside B U l.strict.le)

theorem projections_length :
    (projections D B U l).length ≤ Fintype.card X ^ 2 :=
  simpleMaps_length _ _ _ _

theorem first_drop {y : Projection U.group (Fintype.card X)} (hy : y ∈ projections D B U l) :
    ∃ p : sectionGroup B.group U.group →* y.T, Surjective p := by
  have hk : (sectionMap B U).ker ≤ y.p.ker :=
    (section_ker B U).le.trans (simpleMaps_sound _ _ _ _ hy)
  obtain ⟨p,hp⟩ := Simple.descend _ (section_onto B U) y.p hk
  refine ⟨p,fun t => ?_⟩
  obtain ⟨a,rfl⟩ := y.onto t
  exact ⟨sectionMap B U a,hp a⟩

theorem empty_abelian [Finite G] (he : projections D B U l = []) :
    IsMulCommutative (sectionGroup B.group U.group) := by
  by_contra hna
  have := section_normal (B := B.group) (U := U.group)
  have hm := (l.kind.resolve_left hna).2.section_minimal
  have : Nontrivial (sectionGroup B.group U.group) :=
    (sectionGroup B.group U.group).nontrivial_iff_ne_bot.mpr hm.nontrivial
  obtain ⟨N,_,_⟩ := exists_simple_quotient (sectionGroup B.group U.group)
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  have := Simple.perfect_of_nonabelian (hm.quotient_nonabelian hna q hq)
  let p := q.comp (sectionMap B U)
  have hk : (inside B U l.strict.le).group ≤ p.ker := by
    intro x hx
    have hx' := (section_ker B U).ge hx
    exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx',map_one])
  obtain ⟨y,hy,_⟩ := simpleMaps_complete (D.restrict U.group) (full U) (generated U)
    (inside B U l.strict.le) p (hq.comp (section_onto B U)) hk
  exact List.not_mem_nil (he ▸ (show y ∈ projections D B U l from hy))

def charge : ℕ :=
  match projections D B U l with
  | [] => abelian (Fintype.card X) (size D B U)
  | y :: _ => factorMass y (full U) (generated U) (size D B U)

theorem charge_eq [Finite G] : charge D B U l = mass (sectionGroup B.group U.group) := by
  rw [charge,size_eq D B U l.strict.le]
  split
  · rename_i he
    have := empty_abelian D B U l he
    exact abelian_mass _ (size_dvd D B U l.strict.le)
  · rename_i y ys he
    obtain ⟨p,hp⟩ := first_drop D B U l (y := y) (he.symm ▸ List.mem_cons_self)
    have hn : ¬ IsMulCommutative (sectionGroup B.group U.group) :=
      fun ha => by
        let := ha
        exact Group.IsPerfect.not_isMulCommutative y.T hp.isMulCommutative
    have := section_normal (B := B.group) (U := U.group)
    rw [factorMass_eq]
    exact simple_power (l.kind.resolve_left hn).2.section_minimal p hp

end GI.Abelian.Heavy.Compute
