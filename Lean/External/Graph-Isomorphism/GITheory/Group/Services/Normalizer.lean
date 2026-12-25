module

public import GITheory.Group.Services.Chief
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# The Sylow normalizer step in the supplement algorithm

At a current subgroup J, take a Sylow subgroup of its intersection
with K and form the normalizer in J. Frattini's argument gives the
same join with K. If no tested prime gives a strict decrease then the
intersection is nilpotent. For a permutation quotient it suffices to
test integers up to the cover degree.
-/

namespace GI

variable {G : Type*} [Group G]

theorem Cover.order_dvd_factorial {X : Type*} [Finite X] (c : Cover X) :
    Nat.card c.denote ∣ (Nat.card X).factorial := by
  rw [← Nat.card_perm]
  refine dvd_trans ?_ c.group.card_subgroup_dvd_card
  rw [← c.order]
  exact Nat.dvd_mul_left _ _

namespace Supplement

/-- The choice at each prime can be made by any Sylow algorithm. -/
abbrev Chooser (K : Subgroup G) :=
  ∀ J : Subgroup G, ∀ p : ℕ, Sylow p (K.subgroupOf J)

variable (K : Subgroup G) (pick : Chooser K)

def nested (J : Subgroup G) (p : ℕ) : Subgroup J :=
  Subgroup.normalizer (((pick J p : Subgroup (K.subgroupOf J)).map
    (K.subgroupOf J).subtype) : Set J)

def step (J : Subgroup G) (p : ℕ) : Subgroup G :=
  if p.Prime then (nested K pick J p).map J.subtype else J

theorem step_le (J : Subgroup G) (p : ℕ) : step K pick J p ≤ J := by
  rw [step]
  split
  · exact Subgroup.map_subtype_le _
  · exact le_rfl

theorem step_sup [Finite G] [K.Normal] (J : Subgroup G) (p : ℕ) :
    step K pick J p ⊔ K = J ⊔ K := by
  refine le_antisymm (sup_le_sup_right (step_le K pick J p) K) (sup_le ?_ le_sup_right)
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have he : nested K pick J p ⊔ K.subgroupOf J = ⊤ :=
      (pick J p).normalizer_sup_eq_top
    have h := congrArg (Subgroup.map J.subtype) he
    rw [Subgroup.map_sup, Subgroup.subgroupOf_map_subtype, Subgroup.map_top,
      Subgroup.subtype_range] at h
    rw [step, ite_eq_left hp]
    exact h.symm.le.trans (sup_le_sup_left inf_le_left _)
  · rw [step, ite_eq_right hp]
    exact le_sup_left

theorem normal_of_fixed [Finite G] {J : Subgroup G} {p : ℕ} [hp : Fact p.Prime]
    (he : step K pick J p = J) (P : Sylow p (K.subgroupOf J)) : P.Normal := by
  rw [step, ite_eq_left hp.out] at he
  have ht : nested K pick J p = ⊤ := by
    apply Subgroup.map_injective J.subtype_injective
    rwa [Subgroup.map_top, Subgroup.subtype_range]
  have hn : (pick J p).Normal :=
    Subgroup.Normal.of_map_subtype (Subgroup.normalizer_eq_top_iff.mp ht)
  have := (pick J p).unique_of_normal hn
  exact P.normal_of_subsingleton

theorem nilpotent_of_fixed [Finite G] (degree : ℕ) (hd : Nat.card G ∣ degree.factorial)
    (J : Subgroup G) (h : ∀ p ≤ degree, step K pick J p = J) :
    Group.IsNilpotent (K.subgroupOf J) := by
  apply (Group.isNilpotent_of_finite_tfae (G := K.subgroupOf J)).out 1 4 rfl rfl |>.mpr
  intro p hp P
  by_cases hdiv : p ∣ Nat.card (K.subgroupOf J)
  · have hle := hp.out.dvd_factorial.mp (hdiv.trans
      ((K.subgroupOf J).card_subgroup_dvd_card.trans (J.card_subgroup_dvd_card.trans hd)))
    exact normal_of_fixed K pick (h p hle) P
  · have he : (P : Subgroup (K.subgroupOf J)) = ⊥ := Subgroup.card_eq_one.mp (by
      rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hdiv, pow_zero])
    rw [he]
    infer_instance

end Supplement

end GI
