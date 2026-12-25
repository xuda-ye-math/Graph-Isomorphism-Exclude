module

public import GITheory.Position.Equalizer.Agreement
public import GITheory.Position.Equalizer.Spread

@[expose] public section

/-!
# One subset orbit suffices

Each first projection stabilizes the parent set. After splitting on
the image of a subset, each branch preserves both halves. This gives
at most 2^|I| branches even at a deep node in a much larger domain.
-/

namespace GI.Position.Equalizer

open Batches WreathAction

universe u v
variable {G X : Type v} {S : Type u} [Group G] [Group S] (w : S →* Wreath G X)
variable [Fintype X] [DecidableEq X] (I J : Finset X) (p : GeneratorCoset (S × S))

omit [DecidableEq X] in
theorem root_ready : ready w Finset.univ p := by
  intro a _
  change (subsets w).act Finset.univ a.1 = _
  ext x
  rw [subsets_mem]
  exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)

theorem halves_ready (hp : ready w I p) {q : GeneratorCoset (S × S)}
    (hq : q ∈ spread (positions w) J p) : ready w J q ∧ ready w (I \ J) q := by
  have he := spread_group _ _ _ hq
  refine ⟨he.le.trans inf_le_right,?_⟩
  intro a ha
  rw [he] at ha
  have h₁ : (subsets w).act I a.1 = I := hp ha.1
  have h₂ : (subsets w).act J a.1 = J := ha.2
  change (subsets w).act (I \ J) a.1 = _
  ext x
  rw [subsets_mem,Finset.mem_sdiff,Finset.mem_sdiff,
    ← subsets_mem w _ a.1,← subsets_mem w J a.1,h₁,h₂]

theorem branch_count (hp : ready w I p) (hj : J ⊆ I) :
    (spread (positions w) J p).length ≤ 2^I.card := by
  let ρ := positions w
  let l := Sift.orbitReps ρ J p.generators
  have h : (l.map (ρ.act J)).toFinset ⊆ I.powerset := by
    intro A hA
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    have he : (subsets w).act I a.1 = I := hp (Sift.orbitReps_inside ρ J p.generators a ha)
    apply Finset.mem_powerset.mpr
    change (subsets w).act J a.1 ⊆ I
    exact (Finset.map_subset_map.mpr hj).trans he.le
  have hlen := Finset.card_le_card h
  have hn : (l.map (ρ.act J)).Nodup := Sift.stages_nodup _ _ _ _
  rw [List.toFinset_card_of_nodup hn,List.length_map,Finset.card_powerset] at hlen
  rw [spread,List.length_map]
  exact hlen

end GI.Position.Equalizer
