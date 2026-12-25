module

public import GITheory.LogSquared.Classical.Cover
public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# A bounded search on a possibly infinite ambient set

A cover need never be listed. Its cardinal bound controls the width
of every pruned list, even transient ones. Strict growth gives a
stopping time using only that same numerical bound.
-/

namespace GI.LogSquared.Classical.Natural
open Sift

variable {G X : Type*} [Group G] (A : RightAction G X) (x : X) {b : ℕ}

theorem width (hc : Covered (A.act x) b) {l : List G}
    (hd : (l.map (A.act x)).Nodup) : l.length ≤ b := by
  classical
  obtain ⟨T,ht,h⟩ := hc
  have sub : (l.map (A.act x)).toFinset ⊆ T := by
    intro y hy
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact h g
  have le := (Finset.card_le_card sub).trans ht
  rwa [List.toFinset_card_of_nodup hd,List.length_map] at le

variable [DecidableEq X] (s : List G)

theorem bounded_complete (hc : Covered (A.act x) b) {g : G} (hg : g ∈ listGroup s) :
    ∃ r ∈ stages A x s b, A.act x r = A.act x g := by
  apply (mem_reached A x s).mp
  by_contra hm
  have h := strict_growth A x s hg b hm
  rw [reached_card] at h
  exact (width A x hc (stages_nodup A x s b)).not_gt h

end GI.LogSquared.Classical.Natural

