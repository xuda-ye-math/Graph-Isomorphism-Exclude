module

public import GITheory.Group.Height.Components
public import GITheory.Group.Splitting.Blocks

@[expose] public section

/-!
# Strict savings for imprimitive permutation groups

An invariant partition with at least two classes and one nonsingleton
class saves two units in its top action and another two units on the
blocks. This uses additivity and normal images only, before general
subgroup monotonicity has been established.
-/

namespace GI.Height.mass

open GI.RightAction GI.Splitting Equiv

universe u

theorem small_degree {X : Type u} [Finite X] (H : Subgroup (Perm X))
    (hx : Nat.card X ≤ 1) : mass H = 0 := by
  have he := H.card_le_card_group
  rw [Nat.card_perm] at he
  exact Nat.eq_zero_of_le_zero ((le_log H).trans
    ((Nat.log_mono_right (he.trans (Nat.factorial_le hx))).trans (by decide)))

theorem strong_sum {ι : Type*} [Fintype ι] (f g : ι → ℕ) (h : ∀ i, f i ≤ g i)
    (i : ι) (hi : f i + 2 ≤ g i) : (∑ j, f j) + 2 ≤ ∑ j, g j := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),add_right_comm]
  exact Nat.add_le_add hi (Finset.sum_le_sum fun j _ => h j)

theorem double_class {X : Type u} [Finite X] {r : Setoid X} (hb : r ≠ ⊥) :
    ∃ i : Quotient r, 2 ≤ Nat.card (Block i) := by
  by_contra! he
  apply hb
  apply bot_unique
  intro x y h
  let i := Quotient.mk r x
  have : Subsingleton (Block i) := by
    by_contra! hn
    exact (he i).not_ge Finite.one_lt_card
  exact congrArg (fun z : Block i => z.val)
    (Subsingleton.elim ⟨x,rfl⟩ ⟨y,Quotient.sound (r.symm h)⟩)

theorem imprimitive {G X : Type u} [Group G] [Finite G] [Finite X] [Nonempty X]
    {ρ : RightAction G X} {r : Setoid X} (hr : ρ.Invariant r)
    (hf : Function.Injective ρ.toPerm) (hb : r ≠ ⊥) (ht : r ≠ ⊤)
    (ih : ∀ {Y : Type u} [Finite Y] (K : Subgroup (Perm Y)), Nat.card Y < Nat.card X →
      2 ≤ Nat.card Y → mass K + 2 ≤ 256 * (Nat.card Y - 1)) :
    mass G + 4 ≤ 256 * (Nat.card X - 1) := by
  classical
  let := Fintype.ofFinite (Quotient r)
  have : Nontrivial (Quotient r) := by
    by_contra! he
    exact ht (Setoid.eq_top_iff.mpr fun x y =>
      Quotient.exact (Subsingleton.elim (Quotient.mk r x) (Quotient.mk r y)))
  have htop := ih (ρ.onBlocks r hr).toPerm.range (blocks_smaller hb) Finite.one_lt_card
  let f := fun i => (hr.onKernel i).toPerm
  have hk : mass hr.kernel ≤ ∑ i, mass (f i).range := by
    apply subdirect Finset.univ f
    intro g hg
    have h := hr.joint_kernel g (fun i => (hg i (Finset.mem_univ i)))
    rw [MonoidHom.ker_eq_bot _ hf,Subgroup.mem_bot] at h
    exact Subtype.ext h
  have hu (i : Quotient r) : mass (f i).range ≤ 256 * (Nat.card (Block i)-1) := by
    by_cases hi : 2 ≤ Nat.card (Block i)
    · exact (Nat.le_add_right _ 2).trans (ih _ (block_smaller ht i) hi)
    rw [small_degree _ (by omega)]
    exact Nat.zero_le _
  obtain ⟨i,hi⟩ := double_class hb
  have hs := strong_sum _ _ hu i (ih _ (block_smaller ht i) hi)
  rw [kernel (ρ.onBlocks r hr).toPerm,← block_cost (r := r),mul_add,Finset.mul_sum]
  change mass hr.kernel + _ + 4 ≤ _
  omega

end GI.Height.mass
