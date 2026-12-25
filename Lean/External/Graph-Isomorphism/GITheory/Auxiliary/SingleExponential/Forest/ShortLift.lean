module

public import GITheory.Auxiliary.SingleExponential.Forest.Independent
public import GITheory.Auxiliary.SingleExponential.Forest.ShortCount

@[expose] public section

/-!
# Lifting cycles on narrow fibers

Cancel the action on every fixed fiber simultaneously. This gives a
lift of a three-cycle moving at most three fibers. Their lifts already
project onto the top alternating group, so normality and the perfect
coordinate images recover every local action.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Fibers

open Equiv
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    {H : Subgroup (Perm X)} (B : Fibers H I) (he : B.next = ⊤)
    (hn : B.outside.ker.map B.p = ⊤) [∀ i, Group.IsPerfect (B.coord i).range]

include he hn

theorem lift_support (a : alternatingGroup I) :
    ∃ k ∈ B.outside.ker, B.p k = a ∧ k.val.support ⊆ a.val.support.biUnion B.block := by
  obtain ⟨g,hg,rfl⟩ := (show a ∈ B.outside.ker.map B.p from hn.symm ▸ Subgroup.mem_top _)
  let z := fun i => if h : g ∈ B.stabilizer i then
    (⟨B.onBlock i ⟨g,h⟩,by rw [B.coord_range]; exact ⟨_,rfl⟩⟩ : (B.coord i).range) else 1
  obtain ⟨v,hv,hz⟩ := B.realize he hn z Finset.univ
  have hk := B.outside.ker.mul_mem (B.outside.ker.inv_mem hv) hg
  refine ⟨v.val⁻¹*g,hk,by rw [map_mul,map_inv,MonoidHom.mem_ker.mp v.property,inv_one,one_mul],?_⟩
  intro x hx
  have hm := Perm.mem_support.mp hx
  have hx' : x ∈ B.domain := by
    by_contra h
    exact hm ((B.outside_ker _).mp hk x h)
  obtain ⟨i,hi⟩ := B.mem_domain.mp hx'
  refine Finset.mem_biUnion.mpr ⟨i,?_,hi⟩
  apply Perm.mem_support.mpr
  intro h
  have e := hz i (Finset.mem_univ _)
  rw [show z i = _ from dite_eq_left ((B.mem_stabilizer _ _).mpr h)] at e
  have t : v.val.val x = g.val x :=
    congrArg (fun f : (B.coord i).range => (f.val ⟨x,hi⟩).val) e
  apply hm
  change v.val.val.symm (g.val x) = x
  rw [← t,symm_apply_apply]

variable {w : ℕ} (hw : ∀ i, (B.block i).card ≤ w) (hs : w ^ 2 ≤ Fintype.card X)
include hw hs

theorem short_top : (shortGroup H.subtype ⊓ B.outside.ker).map B.p = ⊤ := by
  rw [← top_le_iff,← alternatingGroup.closure_isThreeCycles_eq_top,Subgroup.closure_le]
  intro a ha
  obtain ⟨k,hk,hp,hb⟩ := B.lift_support he hn a
  refine ⟨k,⟨Subgroup.subset_closure ?_,hk⟩,hp⟩
  have h := (Finset.card_le_card hb).trans (Finset.card_biUnion_le_card_mul _ _ w
    (fun i _ => hw i))
  rw [ha.card_support] at h
  exact (Nat.pow_le_pow_left h 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs)

theorem short_match (g : H) :
    ∃ k ∈ shortGroup H.subtype, (∀ x ∈ B.domain, k.val x = g.val x) ∧
      ∀ x ∉ B.domain, k.val x = x := by
  obtain ⟨k,hk,t⟩ := B.realize_domain he (B.short_top he hn hw hs) g
  exact ⟨k,hk.1,t,(B.outside_ker _).mp hk.2⟩

end GI.Auxiliary.SingleExponential.Forest.Fibers
