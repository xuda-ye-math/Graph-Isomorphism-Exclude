module

public import GITheory.Auxiliary.SingleExponential.Forest.Imprimitive
public import GITheory.Auxiliary.SingleExponential.Forest.Transport
public import GITheory.Auxiliary.SingleExponential.Forest.Arithmetic
public import GITheory.Group.Primitive.Order

@[expose] public section

/-!
# Local normalization

Kill an affordable primitive image on an entire vertex orbit or force
even transitions there. Both operations pay the actual relative index
from the retained bank. Repeating them and the free block refinements
terminates with a reduced tree.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {u : Finset X}

theorem Routes.trivialize (d : Routes H u) (ha : H ≤ T.aut) (hu : u ∈ T.active H)
    (hb : Nat.card (T.image H u) ≤ 2 ^ (97 * (T.children u).card)) :
    ∃ K, T.Step H T K ∧ T.bank K < T.bank H ∧
      ∀ g : H, g.val ∈ K ↔ ∀ v, d.spin ha g v = 1 := by
  obtain ⟨K,hK,hc,hm,ht⟩ := d.transitions ha (MonoidHom.id (T.image H u))
  have hi : orbit H u ⊆ T.idle K := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨T.active_node (orbit_active ha hu hv),bot_unique ?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := ht ⟨v,hv⟩ k hk
    change j = 1 at hj
    subst j
    exact Subgroup.mem_bot.mpr (map_one (carryChildren (ha (d.pick ⟨v,hv⟩).property)
      (d.picked ⟨v,hv⟩)).permCongrHom)
  have h := Refines.cut T hK
  have hd := h.charge (orbit_active ha hu) hi (Finset.empty_subset _) (by simp)
  have he : (∑ v ∈ orbit H u, T.excess v) = (orbit H u).card * ((T.children u).card - 1) := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl (fun _ hv => congrArg (· - 1) (arity_orbit ha hv))
  rw [he,Finset.card_empty,add_zero] at hd
  have hl := T.arity (T.active_large hu)
  have hp := Finset.card_pos.mpr (show (orbit H u).Nonempty from ⟨_,self_orbit H u⟩)
  have hn := Nat.mul_pos hp (show 0 < (T.children u).card - 1 by omega)
  exact ⟨K,h.step (hK.trans ha) (hc.trans (power_bound _ _ _ _ hb hl)) hd,by omega,hm⟩

theorem Routes.parity (d : Routes H u) (ha : H ≤ T.aut) (hu : u ∈ T.odd H) :
    ∃ K, T.Step H T K ∧ T.bank K < T.bank H ∧
      ∀ g : H, g.val ∈ K ↔ ∀ v, Perm.sign (d.spin ha g v).val = 1 := by
  obtain ⟨K,hK,hc,hm,ht⟩ := d.transitions ha (Perm.sign.comp (T.image H u).subtype)
  have ho : Disjoint (orbit H u) (T.odd K) := by
    apply Finset.disjoint_left.mpr
    intro v hv he
    apply (Finset.mem_filter.mp he).2
    intro k hk
    obtain ⟨j,hj,rfl⟩ := ht ⟨v,hv⟩ k hk
    rw [Perm.mem_alternatingGroup,Perm.sign_permCongr]
    exact hj
  rw [Nat.card_eq_fintype_card,Fintype.card_units_int] at hc
  have h := Refines.cut T hK
  have hd := h.charge (Finset.empty_subset _) (Finset.empty_subset _) (orbit_odd ha hu) ho
  rw [Finset.sum_empty,mul_zero,add_zero] at hd
  have := Finset.card_pos.mpr (show (orbit H u).Nonempty from ⟨_,self_orbit H u⟩)
  exact ⟨K,h.step (hK.trans ha) hc hd,by omega,hm⟩

theorem affordable (hp : (Primitive.action (T.image H u)).Primitive)
    (he : T.image H u ≤ alternatingGroup (T.children u))
    (hn : 1024 ≤ (T.children u).card → T.image H u ≠ alternatingGroup (T.children u)) :
    Nat.card (T.image H u) ≤ 2 ^ (97 * (T.children u).card) := by
  by_cases hs : (T.children u).card < 1024
  · refine (Subgroup.card_le_card_group _).trans ?_
    rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact small_factorial _ _ (by omega)
  have hne := hn (le_of_not_gt hs)
  simpa only [Fintype.card_coe] using Primitive.order hp (fun h => hne (le_antisymm he h))

def Reduced (T : Tree X) (H : Subgroup (Perm X)) : Prop :=
  ∀ u ∈ T.active H, 1024 ≤ (T.children u).card ∧
    T.image H u = alternatingGroup (T.children u)

theorem local_step (ha : H ≤ T.aut) (hn : ¬ T.Reduced H) :
    ∃ U K, T.Step H U K ∧ U.bank K < T.bank H := by
  unfold Reduced at hn
  push Not at hn
  obtain ⟨u,hu,hn⟩ := hn
  by_cases hp : (Primitive.action (T.image H u)).Primitive
  · by_cases he : T.image H u ≤ alternatingGroup (T.children u)
    · obtain ⟨K,hk,hd,_⟩ := (Routes.some H u).trivialize ha hu (affordable hp he hn)
      exact ⟨T,K,hk,hd⟩
    obtain ⟨K,hk,hd,_⟩ := (Routes.some H u).parity ha
      (Finset.mem_filter.mpr ⟨T.active_node hu,he⟩)
    exact ⟨T,K,hk,hd⟩
  obtain ⟨U,h⟩ := imprimitive ha hu hp
  exact ⟨U,H,h⟩

theorem reduce {T : Tree X} {H : Subgroup (Perm X)} (ha : H ≤ T.aut) : ∃ U K, T.Step H U K ∧ U.Reduced K := by
  by_cases h : T.Reduced H
  · exact ⟨T,H,(Refines.cut _ le_rfl).relabel ha,h⟩
  obtain ⟨U,K,hk,hd⟩ := local_step ha h
  obtain ⟨V,L,hl,hr⟩ := reduce hk.valid
  exact ⟨V,L,hk.trans hl,hr⟩
termination_by T.bank H

end GI.Auxiliary.SingleExponential.Forest.Tree
