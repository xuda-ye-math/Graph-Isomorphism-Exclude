module

public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Capping a Schreier search by the orbit size

The breadth-first lists retain the same representatives in the same
order when the bound on the number of rounds is replaced by any upper
bound on the actual orbit. This applies even when the full action
domain would be too large to enumerate.
-/

namespace GI.Sift

variable {G X : Type*} [Group G] (ρ : RightAction G X) (x : X) [DecidableEq X]

theorem prune_extends (l r : List G) (h : (l.map (ρ.act x)).Nodup) :
    l <+: prune ρ x (l ++ r) := by
  induction l with
  | nil => exact List.nil_prefix
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    obtain ⟨t,ht⟩ := ih h.2
    have hf : l.filter (fun y => decide (ρ.act x y ≠ ρ.act x a)) = l := by
      apply List.filter_eq_self.mpr
      exact fun b hb => decide_eq_true fun he => h.1 (List.mem_map.mpr ⟨b,hb,he⟩)
    rw [List.cons_append,prune,← ht,List.filter_append,hf]
    exact ⟨_,rfl⟩

variable (s : List G)

theorem stages_extend {m n : ℕ} (h : m ≤ n) : stages ρ x s m <+: stages ρ x s n := by
  induction n,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    apply ih.trans
    rw [stages,expand]
    exact prune_extends _ _ _ _ (stages_nodup _ _ _ _)

variable [Fintype X]

theorem stages_width (n : ℕ) : (stages ρ x s n).length ≤ (orbitReps ρ x s).length := by
  rw [orbitReps,← reached_card,← reached_card]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨r,hr,rfl⟩ := (mem_reached ρ x s).mp hy
  exact (mem_reached ρ x s).mpr (orbitReps_complete _ _ _ (stages_inside _ _ _ _ r hr))

theorem stages_eq_orbitReps {n : ℕ} (h : (orbitReps ρ x s).length ≤ n) :
    stages ρ x s n = orbitReps ρ x s := by
  rcases le_total (Fintype.card X) n with hn|hn
  · exact ((stages_extend ρ x s hn).sublist.eq_of_length_le (stages_width ρ x s n)).symm
  apply (stages_extend ρ x s hn).sublist.eq_of_length_le
  rw [← reached_card,← reached_card]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (mem_reached ρ x s).mp hy
  by_contra he
  have hs := strict_growth ρ x s (stages_inside _ _ _ _ _ hg) n he
  rw [reached_card] at hs
  exact ((stages_width ρ x s n).trans h).not_gt hs

end GI.Sift
