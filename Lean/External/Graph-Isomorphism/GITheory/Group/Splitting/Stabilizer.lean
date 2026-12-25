module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import GITheory.Group.Splitting.Orders

@[expose] public section

/-!
# The cost of prescribing a set of letters

The orbit of the set costs at most a binomial coefficient. Prescribing
the individual images costs a further factor controlled by the order
bound for the induced permutation group.
-/

namespace GI.Splitting

open Equiv MulAction
open scoped Pointwise

theorem orbit_formula (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (y : Y) :
    Nat.card G = Nat.card (orbit G y) * Nat.card (stabilizer G y) := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G y)]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup _

variable {X : Type*} [Fintype X] (H : Subgroup (Perm X)) (s : Finset X)

theorem orbit_sets : Nat.card (orbit H (s : Set X)) ≤ (Fintype.card X).choose s.card := by
  classical
  let f : orbit H (s : Set X) → {t : Finset X // t.card = s.card} := fun y =>
    ⟨y.val.toFinset,by
      obtain ⟨g,hg⟩ := mem_orbit_iff.mp y.property
      rw [← hg, ← Set.ncard_eq_toFinset_card',Set.ncard_smul_set,Set.ncard_coe_finset]⟩
  have hi : Function.Injective f := by
    intro a b h
    have he : a.val.toFinset = b.val.toFinset := congrArg Subtype.val h
    exact Subtype.ext (by simpa using congrArg (fun t : Finset X => (t : Set X)) he)
  simpa only [Nat.card_eq_fintype_card (α := {t : Finset X // t.card = s.card}),
    Fintype.card_finset_len] using Nat.card_le_card_of_injective _ hi

abbrev points := fixingSubgroup H (s : Set X)

theorem setwise_bound {n : ℕ} (h : Limited n H) :
    Nat.card (stabilizer H (s : Set X)) ≤ scale n ^ s.card * Nat.card (points H s) := by
  classical
  let L := stabilizer H (s : Set X)
  let p := toPermHom L (s : Set X)
  have hp := section_size p.range ((h.sub L).image p)
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset] at hp
  have hu := hp.trans (Nat.pow_le_pow_right (scale_pos n) (Nat.sub_le s.card 1))
  have hk (g : p.ker) : g.val.val ∈ points H s := by
    apply (mem_fixingSubgroup_iff H).mpr
    intro x hx
    have he : p g.val = 1 := g.property
    exact congrArg Subtype.val (DFunLike.congr_fun he (⟨x,hx⟩ : (s : Set X)))
  have hi : Function.Injective (fun g : p.ker => (⟨g.val.val,hk g⟩ : points H s)) :=
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun g : points H s => g.val) he))
  change Nat.card L ≤ _
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange p).toEquiv]
  exact Nat.mul_le_mul hu (Nat.card_le_card_of_injective _ hi)

theorem prescribed {n : ℕ} (h : Limited n H) :
    Nat.card H ≤ (Fintype.card X).choose s.card * (scale n ^ s.card * Nat.card (points H s)) :=
  (orbit_formula H (s : Set X)).le.trans (Nat.mul_le_mul (orbit_sets H s) (setwise_bound H s h))

end GI.Splitting
