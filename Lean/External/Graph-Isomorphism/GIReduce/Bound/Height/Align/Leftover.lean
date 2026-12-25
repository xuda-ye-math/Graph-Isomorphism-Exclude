module

public import GIReduce.Bound.Height.Align.Single
public import GIReduce.Bound.Height.Sections

@[expose] public section

/-!
# The residual abelian comparison on the original presentation

Keep the full original witness in the frame. The first perfect part
is the new lower denominator. The remaining discrepancy modulo this
denominator is the image of the old abelian part.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Linked Subgroup

private theorem abelian_image {G H K : Type} [Group G] [Group H] [Group K]
    (p : G →* H) (q : G →* K) (f : H →* K) (hf : f.comp p = q)
    (A C : Subgroup G) (ha : A ≤ q.ker) (hc : IsMulCommutative (C.map p)) :
    IsMulCommutative ((A ⊔ C).map q) := by
  rw [Subgroup.map_sup,(Subgroup.map_eq_bot_iff _).mpr ha,bot_sup_eq,← hf,← Subgroup.map_map]
  exact (f.subgroupMap_surjective (C.map p)).isMulCommutative

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem leftover_above : (F.partSlice (some false)).group ≤ F.leftover.group :=
  le_sup_left

theorem leftover_full : j.cover.denominator ≤ (F.partSlice (some false)).group :=
  F.partSlice_full _

theorem leftover_inside : F.leftover.group ≤ F.kernel :=
  (le_sup_right.trans F.leftover_sum.le).trans F.witnessSlice_le

theorem leftover_abelian :
    IsMulCommutative (F.leftover.group.map (F.partSlice (some false)).cover.project) :=
  abelian_image j.cover.project (F.partSlice (some false)).pairMap
    (lower _ F.leftover_full) (lower_comp _ F.leftover_full) _ _
    (F.partSlice (some false)).pairMap_ker.ge F.part_abelian

variable (ht : F.top.ker = F.kernel) (hd : 5 ≤ d) (fee : ℕ)

noncomputable def latePairs : Query (fun q : (F.lateStage ht).Job => q.Reply) (j.single hd).Pairs :=
  ((F.lateStage ht).solve fee).bind (fun a => .charge fee (.done (singlePairs j hd a)))

variable (f : ∀ q : (F.lateStage ht).Job, q.Reply)

theorem latePairs_requests :
    (F.latePairs ht hd fee).requests f = ((F.lateStage ht).solve fee).requests f := by
  simp [latePairs,Query.requests]

theorem latePairs_valid (hf : ∀ q ∈ (F.latePairs ht hd fee).requests f, q.Good (f q)) :
    (j.single hd).Valid F.leftover ((F.latePairs ht hd fee).run f) := by
  rw [F.latePairs_requests] at hf
  rw [latePairs,Query.run_bind]
  exact singlePairs_valid j hd _ F.leftover
    ((F.lateStage ht).solve_exact fee f _ (F.late_remainder ht) hf)

theorem latePairs_short : (j.single hd).ShortList ((F.latePairs ht hd fee).run f) := by
  rw [latePairs,Query.run_bind]
  exact singlePairs_short j hd _ ((F.lateStage ht).solve_short fee f)

theorem latePairs_visits : ((F.latePairs ht hd fee).run f).visits = 0 := by
  rw [latePairs,Query.run_bind]
  rfl

theorem latePairs_price :
    (F.latePairs ht hd fee).localCost f ≤ 5*fee ∧
    (F.lateStage ht).Shape ((F.latePairs ht hd fee).requests f) := by
  rw [F.latePairs_requests]
  refine ⟨?_,(F.lateStage ht).solve_shape _ _⟩
  have h := ((F.lateStage ht).solve_price fee f).1
  simp only [latePairs,Query.localCost_bind,Query.localCost]
  omega

end GI.Faithful.Ordinary.Frame
