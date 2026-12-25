module

public import GITheory.Auxiliary.SingleExponential.Forest.Locate
public import GITheory.Group.Simple.Alternating.Natural
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

@[expose] public section

/-!
# Alternating actions on a system of narrow fibers

The stabilizer of one fiber induces a small permutation group on it.
The simple action on the remaining indices cannot factor through this
group. Thus the pointwise stabilizer still induces the entire alternating
point stabilizer, and the kernel on indices realizes every local value.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv GI.Position.Batches.Mixed

theorem alternating_double {I : Type} [Fintype I] [DecidableEq I]
    (hn : 4 ≤ Nat.card I) {i j k l : I} (h : i ≠ j) (h' : k ≠ l) :
    ∃ g : alternatingGroup I, g.val i = k ∧ g.val j = l := by
  have := alternatingGroup.isMultiplyPretransitive I
  have hd : MulAction.IsMultiplyPretransitive (alternatingGroup I) I 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card I - 2) (by omega) (Nat.sub_le _ _)
  exact MulAction.is_two_pretransitive_iff.mp hd h h'

theorem alternating_transitive {I : Type} [Fintype I] [DecidableEq I]
    (hn : 4 ≤ Nat.card I) (i j : I) : ∃ g : alternatingGroup I, g.val i = j := by
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨l,hl⟩ := exists_ne j
  obtain ⟨g,hg,_⟩ := alternating_double hn hk.symm hl.symm
  exact ⟨g,hg⟩

theorem map_ker_of_large {G S A : Type} [Group G] [Group S] [Group A] [Finite A]
    [IsSimpleGroup S] (p : G →* S) (hp : Function.Surjective p)
    (q : G →* A) (hc : Nat.card A < Nat.card S) : q.ker.map p = ⊤ := by
  apply Simple.map_ker_eq_top p hp
  intro h
  obtain ⟨_,hs,_⟩ := Simple.descend_range q p hp h
  exact hc.not_ge ((Nat.card_le_card_of_surjective _ hs).trans (Subgroup.card_le_card_group _))

variable {X I : Type} [Fintype I] [DecidableEq I]

structure Fibers (H : Subgroup (Perm X)) (I : Type) [Fintype I] [DecidableEq I] where
  p : H →* alternatingGroup I
  onto : Function.Surjective p
  large : 1024 ≤ Nat.card I
  block : I → Finset X
  occupied : ∀ i, (block i).Nonempty
  separate : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  move : ∀ g i, regions X g.val (block i) = block ((p g).val i)
  narrow : ∀ i, (block i).card + 2 ≤ Nat.card I

namespace Fibers

variable {H : Subgroup (Perm X)} (B : Fibers H I)

include B in
theorem small : 4 ≤ Nat.card I := le_trans (by decide : 4 ≤ 1024) B.large

def stabilizer (i : I) := (MulAction.stabilizer (alternatingGroup I) i).comap B.p

theorem mem_stabilizer (g : H) (i : I) :
    g ∈ B.stabilizer i ↔ (B.p g).val i = i := Iff.rfl

theorem equivariant (g : H) (i : I) {x : X} :
    g.val x ∈ B.block ((B.p g).val i) ↔ x ∈ B.block i := by
  rw [← B.move,move_mem]

theorem fixes (i : I) {g : H} (hg : g ∈ B.stabilizer i) : Stable g.val (B.block i) :=
  move_eq.mp ((B.move g i).trans (congrArg B.block ((B.mem_stabilizer g i).mp hg)))

theorem stabilizes (i : I) {g : H} {x : X} (hx : x ∈ B.block i)
    (hy : g.val x ∈ B.block i) : g ∈ B.stabilizer i := by
  apply (B.mem_stabilizer _ _).mpr
  by_contra hn
  exact Finset.disjoint_left.mp (B.separate _ _ hn) ((B.equivariant g i).mpr hx) hy

theorem ker_le (i : I) : B.p.ker ≤ B.stabilizer i := by
  intro g hg
  rw [B.mem_stabilizer,MonoidHom.mem_ker.mp hg]
  rfl

def onBlock (i : I) : B.stabilizer i →* Perm (B.block i) :=
  restrictPerm (H.subtype.comp (B.stabilizer i).subtype) _ (fun g => B.fixes i g.property)

def pointwise (i : I) : Subgroup H := (B.onBlock i).ker.map (B.stabilizer i).subtype

theorem mem_pointwise {g : H} {i : I} :
    g ∈ B.pointwise i ↔ ∀ x ∈ B.block i, g.val x = x := by
  constructor
  · rintro ⟨k,hk,rfl⟩ x hx
    exact congrArg (fun z : Perm (B.block i) => (z ⟨x,hx⟩).val) (MonoidHom.mem_ker.mp hk)
  intro h
  obtain ⟨x,hx⟩ := B.occupied i
  refine ⟨⟨g,B.stabilizes i hx (by rwa [h x hx])⟩,MonoidHom.mem_ker.mpr ?_,rfl⟩
  exact Perm.ext fun x => Subtype.ext (h x.val x.property)

theorem pointwise_le (i : I) : B.pointwise i ≤ B.stabilizer i := Subgroup.map_subtype_le _

theorem pointwise_lift (i : I) (a : alternatingGroup I) (ha : a.val i = i) :
    ∃ g ∈ B.pointwise i, B.p g = a := by
  let U := MulAction.stabilizer (alternatingGroup I) i
  have := B.large
  have hi := Alternating.point_simple (by omega : 6 ≤ Nat.card I) i
  have hc : Nat.card (Perm (B.block i)) < Nat.card U := by
    rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_coe]
    have := B.narrow i
    exact (Nat.factorial_le (by omega)).trans_lt (Alternating.point_size B.small i).1
  have hp := B.p.subgroupComap_surjective U B.onto
  have hm := map_ker_of_large _ hp (B.onBlock i) hc
  obtain ⟨g,hg,he⟩ := (show (⟨a,ha⟩ : U) ∈ (B.onBlock i).ker.map _ from
    hm.symm ▸ Subgroup.mem_top _)
  exact ⟨g.val,⟨g,hg,rfl⟩,congrArg Subtype.val he⟩

theorem pointwise_transitive {i j k : I} (hj : i ≠ j) (hk : i ≠ k) :
    ∃ g ∈ B.pointwise i, (B.p g).val j = k := by
  obtain ⟨a,hai,haj⟩ := alternating_double B.small hj hk
  obtain ⟨g,hg,rfl⟩ := B.pointwise_lift _ _ hai
  exact ⟨g,hg,haj⟩

def coord (i : I) : B.p.ker →* Perm (B.block i) :=
  (B.onBlock i).comp (Subgroup.inclusion (B.ker_le i))

theorem coord_apply (i : I) (g : B.p.ker) (x : B.block i) :
    (B.coord i g x).val = g.val.val x.val := rfl

theorem coord_range (i : I) : (B.coord i).range = (B.onBlock i).range := by
  refine le_antisymm (fun _ ⟨g,hg⟩ => ⟨Subgroup.inclusion (B.ker_le i) g,hg⟩) ?_
  rintro _ ⟨g,rfl⟩
  obtain ⟨k,⟨l,hl,rfl⟩,he⟩ := B.pointwise_lift i _ ((B.mem_stabilizer _ _).mp g.property)
  change B.p l.val = B.p g.val at he
  have hm : g.val * l.val⁻¹ ∈ B.p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,← he,mul_inv_cancel]
  refine ⟨⟨_,hm⟩,?_⟩
  change B.onBlock i (g*l⁻¹) = _
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp hl,inv_one,mul_one]

end Fibers
end GI.Auxiliary.SingleExponential.Forest
