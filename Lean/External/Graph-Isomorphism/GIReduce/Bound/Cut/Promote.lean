module

public import GIReduce.Bound.Cut.Generators

@[expose] public section

/-!
# Moving the cosets to the split ambient group

Only the ambient group expands. The two cosets use the inclusion, so their
intersection remains in the old group. A total pullback on raw replies uses
the membership test for the old group and is exact for every correct reply.
-/

namespace GI.Faithful.Terminal

open GI.Bound

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p)

def promote : Input d where
  degree := x.degree
  cover := t.cover
  classBound := GammaHat.of_surjective t.cover.project t.cover.project_surjective t.extended_class
  left := x.left.project t.embed
  right := x.right.project t.embed
  left_full := bot_le
  right_full := bot_le
  faithful := rfl
  compact := by
    refine ⟨t.shorten_length _, Nat.zero_le _, ?_, ?_⟩
    · simpa only [GeneratorCoset.project,List.length_map] using x.compact.2.2.1
    · simpa only [GeneratorCoset.project,List.length_map] using x.compact.2.2.2

theorem promote_target : t.promote.target = t.embed '' x.target := by
  change (x.left.project t.embed).solutions ∩ (x.right.project t.embed).solutions =
    t.embed '' (x.left.solutions ∩ x.right.solutions)
  rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct, Set.image_inter t.embed_injective]

def old (e : t.extended) := t.member (x.cover.generators.map t.embed) e

theorem old_iff (e : t.extended) : t.old e = true ↔ e ∈ t.embed.range := by
  rw [old, t.member_spec, listGroup_map, x.cover.generated,Subgroup.map_top]

def retract (e : t.extended) : x.cover.group :=
  if h : t.old e then
    ⟨e.val,by
      obtain ⟨g,rfl⟩ := (t.old_iff e).mp h
      exact g.property⟩
  else 1

theorem embed_retract {e : t.extended} (he : e ∈ t.embed.range) : t.embed (t.retract e) = e := by
  rw [retract, dite_eq_left ((t.old_iff e).mpr he)]
  rfl

def pull (r : GeneratorCoset t.extended) : GeneratorCoset x.cover.group :=
  ⟨r.generators.map t.retract,t.retract r.rep⟩

theorem pull_project (r : GeneratorCoset t.extended) (hr : t.promote.Good (some r)) :
    (t.pull r).project t.embed = r := by
  obtain ⟨hg,hw⟩ := t.promote.toInternal.full_subgroup r hr
  have hall : listGroup r.generators ≤ t.embed.range := by
    refine hg.le.trans ?_
    apply le_trans inf_le_left
    change listGroup (x.left.generators.map t.embed) ≤ _
    rw [listGroup_map]
    exact Subgroup.map_le_range _ _
  rw [t.promote_target] at hw
  obtain ⟨g,_,he⟩ := hw
  have hgen : (r.generators.map t.retract).map t.embed = r.generators := by
    rw [List.map_map]
    exact List.map_congr_left (fun _ h => t.embed_retract (hall (Subgroup.subset_closure h)))
      |>.trans (List.map_id _)
  change GeneratorCoset.mk ((r.generators.map t.retract).map t.embed) (t.embed (t.retract r.rep)) = r
  rw [hgen, t.embed_retract (show r.rep ∈ t.embed.range from ⟨g,he⟩)]

def recover (r : t.promote.Reply) : x.Reply := r.map t.pull

theorem recover_good (r : t.promote.Reply) (hr : t.promote.Good r) :
    x.Good (t.recover r) := by
  refine ⟨Set.image_injective.mpr t.embed_injective ?_,?_⟩
  · rw [← t.promote_target,← hr.1]
    cases r with
    | none => exact Set.image_empty _
    | some a =>
      change t.embed '' (t.pull a).solutions = a.solutions
      exact (GeneratorCoset.project_correct t.embed (t.pull a)).symm.trans
        (congrArg GeneratorCoset.solutions (t.pull_project a hr))
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [pull, List.length_map]
    exact hr.2 b hb

end GI.Faithful.Terminal
