module

public import GITheory.Vector.Selection.Reserve

@[expose] public section

/-!
# Choosing a bounded union of child blocks

It is enough to find one parent with at least b active points and with
at most b in each child. Among unions reaching b choose one of minimum
cardinality in the child index set. The argument also works for b = 1,
empty children and overlapping sets.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

namespace Site

variable (v : Site ρ) (E : Finset X) (b : ℕ)

structure Ready : Prop where
  enough : b ≤ (v.portion E Finset.univ).card
  small : ∀ i, (E ∩ v.children i).card ≤ b

theorem thin (he : b ≤ (v.portion E Finset.univ).card) :
    ∃ s : Finset (Fin v.arity), s.card ≤ b ∧ b ≤ (v.portion E s).card := by
  obtain ⟨t,ht,hc⟩ := Finset.exists_subset_card_eq he
  have h (x : t) : ∃ i, x.val ∈ v.children i := by
    obtain ⟨_,i,_,hi⟩ := (v.mem_portion _ _ _).mp (ht x.property)
    exact ⟨i,hi⟩
  choose f hf using h
  refine ⟨t.attach.image f,Finset.card_image_le.trans_eq (Finset.card_attach.trans hc),?_⟩
  apply hc.ge.trans
  apply Finset.card_le_card
  intro x hx
  refine (v.mem_portion _ _ _).mpr ⟨(Finset.mem_inter.mp (ht hx)).1,_,?_,hf ⟨x,hx⟩⟩
  exact Finset.mem_image.mpr ⟨_,Finset.mem_attach _ ⟨x,hx⟩,rfl⟩

def good (s : Finset (Fin v.arity)) : Prop :=
  s.card ≤ b ∧ b ≤ (v.portion E s).card ∧ (v.portion E s).card ≤ 2*b

instance decidableGood (s : Finset (Fin v.arity)) : Decidable (v.good E b s) := by
  unfold good
  infer_instance

theorem pick (h : v.Ready E b) (hb : 0 < b) : ∃ s, v.good E b s := by
  obtain ⟨s,hs,hc⟩ := v.thin E b h.enough
  let all := Finset.univ.filter fun r : Finset (Fin v.arity) => b ≤ (v.portion E r).card
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image all Finset.card
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  have hr' := (Finset.mem_filter.mp hr).2
  refine ⟨r,(hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)).trans hs,hr',?_⟩
  obtain ⟨i,hi⟩ : r.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hr'
    simp [portion] at hr'
    omega
  have hlt : (v.portion E (r.erase i)).card < b := by
    by_contra! he
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  have eq : v.portion E r = (E ∩ v.children i) ∪ v.portion E (r.erase i) := by
    conv_lhs => rw [← Finset.insert_erase hi]
    rw [portion,Finset.biUnion_insert,Finset.inter_union_distrib_left]
    rfl
  rw [eq,two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h.small _) hlt.le)

end Site
end GI.Selection
