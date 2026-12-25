module

public import GIReduce.Table.Fixed.Estimates.Radical.Structure
public import GITheory.Group.Simple.Regular

@[expose] public section

/-!
# Simultaneous socle columns for every primitive image

A nontrivial solvable base supplies an abelian minimal normal subgroup
for the affine bound. At a trivial base each column acts transitively.
Any two of them centralizing a third must coincide, since the centralizer
acts freely. Neither bound needs a search for a first chief factor.
-/

namespace GI.Tables.Fixed.Radical.State

open GI.ChiefStep GI.Simple

variable {d k a : ℕ} {x : ImageTask d k} (s : State x a)

theorem abelian_first (h : s.base.group ≠ ⊥) :
    ∃ F : First x, IsMulCommutative F.U := by
  obtain ⟨M,hm,hle,hmin⟩ := exists_minimalNormal _ h
  have : Group.IsSolvable M :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  obtain ⟨gs,hgs,_⟩ := RightAction.exists_short_generators M
  let l := gs.map M.subtype
  have hl : listGroup (Fibers.compress x.base l) = M := by
    rw [Fibers.compress_exact]
    unfold l
    rw [listGroup_map,hgs,Subgroup.map_top,Subgroup.subtype_range]
  exact ⟨⟨M,hm,hmin,_,hl,Fibers.compress_length _ _⟩,hmin.abelian_of_solvable⟩

theorem small_uniform : Nat.card s.base.group ≤ x.b ^ 14 := by
  by_cases h : s.base.group = ⊥
  · rw [h,Subgroup.card_bot]
    exact Nat.one_le_pow _ _ (Nat.zero_lt_of_lt x.large)
  obtain ⟨F,hF⟩ := s.abelian_first h
  exact s.small F hF

variable (hb : s.base.group = ⊥)

include hb

theorem column_transitive (c : Column s.base a) :
    ((RightAction.ofPerm x.P.subtype).comap c.upper.group.subtype).Transitive := by
  apply x.primitive.normal_transitive (faithful x)
  exact c.step.chief.strict.ne' ∘ fun h => h.trans hb.symm

theorem column_width (c : Column s.base a) : c.count ≤ Nat.clog 2 x.b := by
  obtain ⟨T,_,_,_,_,⟨e⟩⟩ := c.power
  let q := QuotientGroup.mk' s.base.group
  have hq : Function.Injective q := q.ker_eq_bot_iff.mp ((QuotientGroup.ker_mk' _).trans hb)
  let w := (c.upper.group.equivMapOfInjective q hq).trans e
  let i : Fin x.b := ⟨0,Nat.zero_lt_of_lt x.large⟩
  have ht := s.column_transitive hb c
  have hu := (transitive_product (powerAction _ w) (power_transitive w ht)
    (power_faithful w (faithful x)) i).1
  rw [Nat.card_fin,Nat.card_fin] at hu
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hu).trans (Nat.log_le_clog _ _)

private theorem centralizes (i j : Fin s.columns.length) (hne : i ≠ j) :
    (s.columns.get i).upper.group ≤
      Subgroup.centralizer ((s.columns.get j).upper.group : Set x.P) := by
  let q := QuotientGroup.mk' s.base.group
  have hq : Function.Injective q := q.ker_eq_bot_iff.mp ((QuotientGroup.ker_mk' _).trans hb)
  intro g hg
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  apply hq
  rw [map_mul,map_mul]
  exact Subgroup.mem_centralizer_iff.mp
    (s.commutes i j hne (Subgroup.mem_map_of_mem q hg)) _ (Subgroup.mem_map_of_mem q hy)

theorem columns_le_two : s.columns.length ≤ 2 := by
  by_contra! h
  let i : Fin s.columns.length := ⟨0,by omega⟩
  let j : Fin s.columns.length := ⟨1,by omega⟩
  let k : Fin s.columns.length := ⟨2,by omega⟩
  have hji : j ≠ i := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  have hki : k ≠ i := fun e => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val e)
  have hkj : k ≠ j := fun e => (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val e)
  let ρ := RightAction.ofPerm x.P.subtype
  let x₀ : Fin x.b := ⟨0,Nat.zero_lt_of_lt x.large⟩
  have free := RightAction.free_centralizer (faithful x)
    (s.column_transitive hb (s.columns.get i)) x₀
  have le : (s.columns.get k).upper.group ≤ (s.columns.get j).upper.group := by
    intro g hg
    obtain ⟨u,hu⟩ := s.column_transitive hb (s.columns.get j) x₀ (ρ.act x₀ g)
    have he : u.val = g := free.unique (s.centralizes hb j i hji u.property)
      (s.centralizes hb k i hki hg) hu
    exact he ▸ u.property
  apply (s.columns.get k).step.nonabelian
  have hle := Subgroup.map_mono (f := QuotientGroup.mk' s.base.group) le
  exact Subgroup.le_centralizer_iff_isMulCommutative.mp
    ((s.commutes k j hkj).trans (Subgroup.centralizer_le hle))

theorem width_bot : (s.columns.map Column.count).sum ≤ 2 * Nat.clog 2 x.b := by
  rw [← List.ofFn_get s.columns,List.map_ofFn,List.sum_ofFn]
  apply le_trans (Finset.sum_le_sum fun i _ => s.column_width hb (s.columns.get i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (s.columns_le_two hb)

omit hb in
theorem width_uniform : (s.columns.map Column.count).sum ≤ 13 * Nat.clog 2 x.b := by
  by_cases h : s.base.group = ⊥
  · exact (s.width_bot h).trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨F,hF⟩ := s.abelian_first h
  exact s.width F hF

end GI.Tables.Fixed.Radical.State
