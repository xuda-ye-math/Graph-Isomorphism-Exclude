module

public import GITheory.Vector.Selection.Quota
public import GIReduce.Vector.Selection.Forest

@[expose] public section

/-!
# Selecting from a fixed hierarchy by a bounded list scan

Test unions of at most b child blocks in the stored parent order and
return the first accepted intersection with the active positions. This
algorithm does not inspect subgroup orders or primitive coordinates.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

variable (l : List (Site ρ)) (E : Finset X) (b : ℕ)

def candidates (v : Site ρ) :=
  ((choices (List.finRange v.arity) b).filter fun s => decide (v.good E b s)).map (v.portion E)

theorem candidate_iff (v : Site ρ) (F : Finset X) :
    F ∈ candidates E b v ↔ v.Realizes E F b ∧ b ≤ F.card ∧ F.card ≤ 2*b := by
  rw [candidates,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨_,hg⟩ := List.mem_filter.mp hs
    have h := of_decide_eq_true hg
    exact ⟨⟨s,h.1,rfl⟩,h.2⟩
  · rintro ⟨⟨s,hs,rfl⟩,h⟩
    exact ⟨s,List.mem_filter.mpr ⟨(mem_choices _ List.mem_finRange).mpr hs,decide_eq_true ⟨hs,h⟩⟩,rfl⟩

theorem candidates_size (v : Site ρ) :
    (candidates E b v).length ≤ 2^v.arity := by
  rw [candidates,List.length_map]
  exact (List.length_filter_le _ _).trans (quota_full _ _)

def select := (l.flatMap (candidates E b)).headD ∅

theorem select_spec (hb : 0 < b) (h : ∃ v ∈ l, v.Ready E b) :
    let F := select l E b
    (∃ v ∈ l, v.Realizes E F b) ∧ F ⊆ E ∧ b ≤ F.card ∧ F.card ≤ 2*b := by
  obtain ⟨v,hv,hr⟩ := h
  obtain ⟨s,hs⟩ := v.pick E b hr hb
  have hhit : v.portion E s ∈ l.flatMap (candidates E b) :=
    List.mem_flatMap.mpr ⟨v,hv,(candidate_iff _ _ _ _).mpr ⟨⟨s,hs.1,rfl⟩,hs.2⟩⟩
  have hmem : select l E b ∈ l.flatMap (candidates E b) := by
    unfold select
    generalize l.flatMap (candidates E b) = xs at *
    cases xs with
    | nil => contradiction
    | cons x xs => exact List.mem_cons_self
  obtain ⟨w,hw,hf⟩ := List.mem_flatMap.mp hmem
  obtain ⟨⟨r,hr,he⟩,hc⟩ := (candidate_iff _ _ _ _).mp hf
  exact ⟨⟨w,hw,r,hr,he⟩,he ▸ Finset.inter_subset_left,hc⟩

variable {d D : ℕ} (A : Family ρ d D)

def Family.choose := select A.sites E b

theorem Family.choose_spec (hb : 0 < b) (he : b ≤ E.card) :
    let F := A.choose E b
    (∃ v ∈ A.sites, v.Realizes E F b) ∧ F ⊆ E ∧ b ≤ F.card ∧ F.card ≤ 2*b :=
  select_spec _ E b hb (A.ready E b hb he)

end GI.Selection
