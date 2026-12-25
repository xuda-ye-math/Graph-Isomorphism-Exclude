module

public import GITheory.Group.Height.Primitive.Strict
public import GITheory.Group.Height.Primitive.Orbit
public import GITheory.Group.Simple.HalfBlocks

@[expose] public section

/-!
# Dyadic budgets and the price of block systems
-/

namespace GI.Height.Alternating

open GI.RightAction Equiv

variable {X G : Type} [Group G] [Finite G] {s t : ℕ}

noncomputable def cost (s : ℕ) := 1 + multiplier * Dyadic.budget coefficient s

theorem cost_mono (hs : 2 ≤ s) (h : s ≤ t) : cost s ≤ cost t :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Dyadic.mono hs h coefficient_pos)) _

theorem cost_large (hs : 2 ≤ s) : multiplier * 2^543 ≤ cost s :=
  (Nat.mul_le_mul_left multiplier (lower hs)).trans (Nat.le_add_left _ 1)

theorem cost_typeI (ht : TypeI s) (hs : 2 ≤ s) : 256 * (s-1) ≤ Dyadic.budget coefficient s := by
  by_cases h : 2^514 ≤ s
  · unfold TypeI at ht
    rw [saturated h] at ht
    unfold altCost at ht
    omega
  exact (le_trans (by omega) (lower hs))

theorem price_cost (s : ℕ) : 1 + price s ≤ cost s :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (raw_le_budget _)) _

theorem sign [Fintype X] [DecidableEq X] (D : Subgroup (Perm X))
    (hs : 5 ≤ Nat.card X) (ha : alternatingGroup X ≤ D) :
    height D ≤ 1 + price (Nat.card X) := by
  have := alternatingGroup.isSimpleGroup hs
  have := GI.Alternating.perfect hs
  let f := Perm.sign.comp D.subtype
  have hk : f.ker = (alternatingGroup X).subgroupOf D := by
    ext x
    exact Perm.mem_alternatingGroup.symm
  have he : At (price (Nat.card X)) f.ker := by
    rw [hk]
    apply At.equiv _ (Subgroup.subgroupOfEquivOfLe ha).symm
    rw [← price_alt hs (Finite.equivFin X).altCongrHom]
    exact At.simple _
  rw [Nat.add_comm]
  exact height.le_iff.mpr (At.kernel f he At.abelian)

theorem block_price [Finite X] {ρ : RightAction G X} {r : Setoid X}
    (ht : ρ.Transitive) (hf : Function.Injective ρ.toPerm)
    (hr : ρ.Invariant r) (hb : r ≠ ⊥) (hu : r ≠ ⊤)
    (h : ¬ TypeI t) (hs : Nat.card X ≤ t)
    (ih : ∀ {Y : Type} [Finite Y] (K : Subgroup (Perm Y)), Nat.card Y < Nat.card X →
      2 ≤ Nat.card Y → height K ≤ cost (Nat.card Y)) :
    height G + 1 ≤ price t := by
  have : Nontrivial (Quotient r) := by
    by_contra! he
    exact hu (Setoid.eq_top_iff.mpr fun x y =>
      Quotient.exact (Subsingleton.elim (Quotient.mk r x) (Quotient.mk r y)))
  have hq := Finite.one_lt_card (α := Quotient r)
  obtain ⟨i,hi⟩ := mass.double_class hb
  let f := fun j => (hr.onKernel j).toPerm
  have hk : At (cost (Nat.card (Block i))) hr.kernel := by
    apply At.subdirect (H := fun j => (f j).range)
      (fun j => (f j).rangeRestrict) (fun j => (f j).rangeRestrict_surjective)
    · intro g hg
      have hm := hr.joint_kernel g (fun j => congrArg Subtype.val (hg j))
      rw [MonoidHom.ker_eq_bot _ hf,Subgroup.mem_bot] at hm
      exact Subtype.ext hm
    intro j
    rw [ht.equal_blocks hr i j]
    exact height.le_iff.mp (ih _ (block_smaller hu j) ((ht.equal_blocks hr i j) ▸ hi))
  let p := (ρ.onBlocks r hr).toPerm
  have hp := height.le_iff.mp (ih p.range (blocks_smaller hb) hq)
  have he := height.le_iff.mpr (At.kernel p hk hp)
  rw [Nat.add_comm] at he
  exact (Nat.add_le_add_right he _).trans
    (product_price h hq hi ((ht.block_product hr i).le.trans hs))

end GI.Height.Alternating

