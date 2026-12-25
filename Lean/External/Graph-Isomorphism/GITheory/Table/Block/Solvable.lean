module

public import GITheory.Table.Block.Base

@[expose] public section

/-!
# Primitive images with a solvable normal subgroup

The last nontrivial term of that subgroup's derived series is an abelian
normal subgroup of the whole image. It therefore supplies a logarithmic
base, even if the rest of the acting group is nonsolvable.
-/

namespace GI.Tables.Image

variable {G : Type} [Group G] {n : ℕ}

private theorem derived_normal (M : Subgroup G) [M.Normal] (i : ℕ) :
    ((Subgroup.derivedSeries M i).map M.subtype).Normal := by
  induction i with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.subtype_range]
    infer_instance
  | succ i hi =>
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_normal _ _

theorem abelian_core (M : Subgroup G) [M.Normal] [Group.IsSolvable M] (hm : M ≠ ⊥) :
    ∃ A : Subgroup G, A ≤ M ∧ A.Normal ∧ IsMulCommutative A ∧ A ≠ ⊥ := by
  have ht := (Subgroup.nontrivial_iff_ne_bot M).mpr hm
  obtain ⟨i, he⟩ := Group.IsSolvable.solvable (G := M)
  induction i with
  | zero => exact False.elim (top_ne_bot he)
  | succ i ih =>
    by_cases hi : Subgroup.derivedSeries M i = ⊥
    · exact ih hi
    let A := (Subgroup.derivedSeries M i).map M.subtype
    have hc : A ≤ Subgroup.centralizer (A : Set G) := by
      apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
      rw [← Subgroup.map_commutator, ← Subgroup.derivedSeries_succ, he, Subgroup.map_bot]
    refine ⟨A, ?_, derived_normal M i, ?_, ?_⟩
    · rintro _ ⟨g, _, rfl⟩
      exact g.property
    · apply isMulCommutative_iff.mpr
      intro a b
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (hc b.property) a.val a.property)
    · intro ha
      exact hi (Subgroup.map_injective M.subtype_injective (ha.trans (Subgroup.map_bot _).symm))

variable (ρ : RightAction G (Fin n))

theorem base_of_solvable_normal (h : ρ.Primitive) (M : Subgroup ρ.toPerm.range)
    [M.Normal] [Group.IsSolvable M] (hm : M ≠ ⊥) : BaseSize ρ (Nat.log 2 n + 1) := by
  obtain ⟨A, _, _, _, ha⟩ := abelian_core M hm
  exact base_of_abelian ρ h A ha

theorem base_of_solvable_image (h : ρ.Primitive) [Group.IsSolvable ρ.toPerm.range] :
    BaseSize ρ (Nat.log 2 n + 1) := by
  have := nontrivial ρ h
  exact base_of_solvable_normal ρ h ⊤ top_ne_bot

theorem base_of_solvable (h : ρ.Primitive) [Group.IsSolvable G] :
    BaseSize ρ (Nat.log 2 n + 1) := by
  have := Group.isSolvable_of_surjective ρ.toPerm.rangeRestrict_surjective
  exact base_of_solvable_image ρ h

theorem base_of_center (h : ρ.Primitive) (hz : Subgroup.center ρ.toPerm.range ≠ ⊥) :
    BaseSize ρ 1 := by
  let x : Fin n := ⟨0, positive ρ h⟩
  have ht := h.range.normal_transitive (faithful_injective ρ) _ hz
  have hf := RightAction.free_centralizer (faithful_injective ρ) ht x
  rw [Subgroup.centralizer_center] at hf
  exact ⟨[x], fun g hg hfix => hf g hg (hfix x List.mem_cons_self), le_rfl⟩

end GI.Tables.Image
