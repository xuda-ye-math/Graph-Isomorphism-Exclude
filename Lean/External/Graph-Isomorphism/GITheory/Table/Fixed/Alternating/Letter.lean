module

public import GITheory.Table.Fixed.Alternating.Triples

@[expose] public section

/-!
# Encoding one letter by a pair of three-cycles

For noncommuting cycles a and b there is exactly one letter moved
by a but fixed by its conjugate by b. A third cycle contains this
letter precisely when every cycle disjoint from both it and the
conjugate is disjoint from a. The latter test is internal to the group.
-/

namespace GI.Tables.Fixed.Recognition

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {a b c : Perm X} {x y : X}

def At (a b : Perm X) (x : X) :=
  x ∈ a.support ∧ x ∉ (b * a * b⁻¹).support

theorem at_iff : At a b x ↔ x ∈ a.support ∧ b⁻¹ x ∉ a.support := by
  rw [At,Perm.support_conj,Finset.mem_map_equiv]
  rfl

theorem At.moves (h : At a b x) : x ∈ b⁻¹.support :=
  Perm.mem_support.mpr fun he => (at_iff.mp h).2 (he.symm ▸ h.1)

theorem At.unique (h : At a b x) (hb : b.IsThreeCycle) (h' : At a b y) : x = y := by
  by_contra hne
  let u := b⁻¹ x
  let v := b⁻¹ y
  have hu : u ∈ b⁻¹.support := Perm.apply_mem_support.mpr h.moves
  have hv : v ∈ b⁻¹.support := Perm.apply_mem_support.mpr h'.moves
  have hg : ({x,y,u,v} : Finset X) ⊆ b⁻¹.support :=
    Finset.insert_subset h.moves (Finset.insert_subset h'.moves
      (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
  have hx := h.1
  have hy := h'.1
  have hn : u ∉ a.support := (at_iff.mp h).2
  have hm : v ∉ a.support := (at_iff.mp h').2
  have huv : u ≠ v := fun e => hne (b⁻¹.injective e)
  have hf : ({x,y,u,v} : Finset X).card = 4 := by
    simp [hne,huv,show x ≠ u by grind,show x ≠ v by grind,show y ≠ u by grind,show y ≠ v by grind]
  have he := Finset.card_le_card hg
  rw [hf,hb.inv.card_support] at he
  omega

theorem At.noncommuting (h : At a b x) : a * b ≠ b * a := by
  intro he
  apply h.2
  rw [← he,mul_inv_cancel_right]
  exact h.1

theorem exists_at (ha : a.IsThreeCycle) (hb : b.IsThreeCycle) (h : a * b ≠ b * a) :
    ∃ x, At a b x := by
  apply Finset.not_subset.mp
  intro hs
  have he := Finset.eq_of_subset_of_card_le hs (by rw [Perm.card_support_conj])
  apply h
  apply invariant ha hb
  intro x hx
  rw [he,Perm.support_conj]
  exact Finset.mem_map.mpr ⟨x,hx,rfl⟩

variable (hx : 9 ≤ Fintype.card X)

include hx in
theorem fresh (s : Finset X) (hs : s.card ≤ 6) (hn : x ∉ s) :
    ∃ a : Perm X, a.IsThreeCycle ∧ x ∈ a.support ∧ Disjoint a.support s := by
  have hl : 1 < ((insert x s)ᶜ).card := by
    rw [Finset.card_compl,Finset.card_insert_of_notMem hn]
    omega
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp hl
  simp only [Finset.mem_compl,Finset.mem_insert,not_or] at hy hz
  let a := swap x y * swap y z
  have he : a.support = {x,y,z} := Perm.support_swap_mul_swap (by
    simp [Ne.symm hy.1,Ne.symm hz.1,hyz])
  refine ⟨a,card_support_eq_three_iff.mp (by rw [he]; simp [Ne.symm hy.1,Ne.symm hz.1,hyz]),
    by rw [he]; simp,?_⟩
  rw [he]
  simp [hn,hy.2,hz.2]

include hx in
theorem at_every (x : X) : ∃ a b : Perm X, a.IsThreeCycle ∧ b.IsThreeCycle ∧ At a b x := by
  obtain ⟨a,ha,hm,_⟩ := fresh hx ∅ (by simp) (show x ∉ (∅ : Finset X) by simp)
  obtain ⟨b,hb,hn,hd⟩ := fresh hx (a.support.erase x)
    (Finset.card_erase_le.trans (by rw [ha.card_support]; decide)) (Finset.notMem_erase _ _)
  refine ⟨a,b,ha,hb,at_iff.mpr ⟨hm,?_⟩⟩
  intro hf
  have he : x ∈ b⁻¹.support := by rwa [Perm.support_inv]
  have hg : b⁻¹ x ∈ b.support := by rw [← Perm.support_inv b]; exact Perm.apply_mem_support.mpr he
  exact Finset.disjoint_left.mp hd hg (Finset.mem_erase.mpr ⟨Perm.mem_support.mp he,hf⟩)

include hx in
theorem incidence (ha : a.IsThreeCycle) (hb : b.IsThreeCycle) (hc : c.IsThreeCycle)
    (h : At a b x) : x ∈ c.support ↔
    ∀ t : Perm X, t.IsThreeCycle → Apart t c → Apart t (b * a * b⁻¹) → Apart t a := by
  have hu : (b * a * b⁻¹).IsThreeCycle :=
    card_support_eq_three_iff.mp (by rw [Perm.card_support_conj,ha.card_support])
  constructor
  · intro hm t ht hd he
    apply (apart_iff ht ha).mpr
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have hs : At a b y := ⟨hy',Finset.disjoint_left.mp ((apart_iff ht hu).mp he) hy⟩
    exact Finset.disjoint_left.mp ((apart_iff ht hc).mp hd) hy (h.unique hb hs ▸ hm)
  · intro hall
    by_contra hn
    have hl := (Finset.card_union_le c.support (b * a * b⁻¹).support).trans
      (show c.support.card + (b * a * b⁻¹).support.card ≤ 6 by rw [hc.card_support,hu.card_support])
    obtain ⟨t,ht,hm,hd⟩ := fresh hx _ hl (show x ∉ _ from fun hg => (Finset.mem_union.mp hg).elim hn h.2)
    obtain ⟨h₁,h₂⟩ := Finset.disjoint_union_right.mp hd
    exact Finset.disjoint_left.mp ((apart_iff ht ha).mp
      (hall t ht ((apart_iff ht hc).mpr h₁) ((apart_iff ht hu).mpr h₂))) hm h.1

end GI.Tables.Fixed.Recognition
