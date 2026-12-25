module

public import GIMachine.First.Quartic.LabelScheme.Equations
public import GIMachine.First.Quartic.LabelScheme.Bounds

@[expose] public section

/-!
# Matching the sparse recursion one expansion at a time

A local tuple search is combined with the first fixed grouping, so
every proper expansion decreases the active cardinality on both sides.
The semantic plan itself is the one used by the table reduction.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label First.Labels

namespace Piece

variable {F : Basis} (x : Piece F)

private theorem sum (b : Cut x.A) : (x.A \ b.part).card + b.part.card = x.A.card := by
  rw [Finset.card_sdiff_of_subset b.sub,Nat.sub_add_cancel (Finset.card_le_card b.sub)]

theorem fixed_correct (hm : x.M ≤ F.ρ.atPoints x.A) (ha : 2 ≤ x.A.card) (tag : Bits)
    (ht : tag.length ≤ 10 * Atom.Probe.space F.s F.k + 8) (j : Job)
    (hr : j.base.room = F.room) (hs : j.size = x.A.card)
    (hw : j.weight = x.A.card ^ 2 * x.occupied.card ^ 2)
    (he : j.answer = tag ++ profile F.S.base (x.fixedPlan hm)) :
    Tree.Correct Job.system j (x.fixedFork hm ha tag) := by
  refine ⟨hr.ge,hr.ge,(x.tag_bound _ tag ht).trans hr.ge,(x.sum _).trans hs.symm,
    (x.fixed_weight ha).trans hw.ge,?_⟩
  change j.answer = _
  rw [he,fixedPlan,Label.Input.fixed,dite_eq_right (by omega : ¬x.A.card = 1)]
  dsimp only
  rw [grouped,← List.append_assoc]
  rfl

theorem local_correct (hc : x.occupied.card ≤ 1) (ha : 2 ≤ x.A.card) :
    profile F.S.base x.clusterPlan = x.refineTag (x.tupleCap hc) ++
      profile F.S.base ((x.localPart hc).fixedPlan (x.locked hc)) := by
  have hs : (x.A.image F.P.parent).card ≤ 1 := hc
  rw [clusterPlan,Label.Input.clustersOn,dite_eq_left hs]
  dsimp only [Label.Input.localListed,Built.enlarge]
  rw [dite_eq_right (by omega : ¬x.A.card = 1)]
  dsimp only [Label.Input.step]
  erw [refined]
  rfl

end Piece

namespace Job

variable (j : Job)

theorem cluster_correct (hf : ¬j.fixed = true) (hc : 2 ≤ j.part.occupied.card) :
    Tree.Correct system j (j.part.clusterFork hc) := by
  let x := j.part
  let y := x.clusterPart hc
  let b := (x.clusterCut hc).lift j.base.P
  have h := x.refine_bound (x.clusterCap hc) x.clusterLimit
  refine ⟨le_rfl,le_rfl,y.tag_bound b _ h,x.sum b,x.cluster_weight hc,?_⟩
  change j.answer = _
  have hs : ¬(j.part.A.image j.base.P.parent).card ≤ 1 := Nat.not_le_of_lt hc
  rw [answer,dite_eq_right hf,Piece.clusterPlan,Label.Input.clustersOn,dite_eq_right hs]
  dsimp only [Label.Input.step]
  erw [refined]
  rw [grouped,← List.append_assoc]
  rfl

theorem correct : Tree.Correct system j j.branch := by
  unfold branch
  split
  · rename_i hs
    exact ⟨hs,j.point_bound hs (j.single hs)⟩
  · rename_i hs
    have ha : 2 ≤ j.part.A.card := by have := j.part.ha; omega
    dsimp only
    split
    · rename_i hf
      apply j.part.fixed_correct (j.lock hf) ha [] (Nat.zero_le _) j rfl rfl rfl
      rw [answer,dite_eq_left hf,List.nil_append]
    · rename_i hf
      split
      · rename_i hc
        apply (j.part.localPart hc).fixed_correct (j.part.locked hc) ha _
          (j.part.refine_bound _ j.base.tuples) j rfl rfl rfl
        rw [answer,dite_eq_right hf]
        exact j.part.local_correct hc ha
      · rename_i hc
        exact j.cluster_correct hf (Nat.lt_of_not_ge hc)

theorem valid : Tree.Valid system :=
  ⟨fun i => i.part.ha,fun i => i.part.mass_pos,key_bound,correct⟩

end Job

end GI.RAM.First.Quartic.LabelScheme
