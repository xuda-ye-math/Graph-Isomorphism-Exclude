module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Equations

@[expose] public section

/-!
# Exact recursive expansion of the label profile

In particular, after a point cut both children again select the
point algorithm. Refinements of index one do not emit a tag.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace Parcel

variable {F : FrameInfo} (x : Parcel F)

private theorem sum (b : Cut x.A) : (x.A \ b.part).card + b.part.card = x.A.card := by
  rw [Finset.card_sdiff_of_subset b.sub,Nat.sub_add_cancel (Finset.card_le_card b.sub)]

theorem fixed_correct (hm : x.M ≤ F.ρ.atPoints x.A) (ha : 2 ≤ x.A.card) (tag : Bits)
    (ht : tag.length ≤ 10 * Atom.Probe.space F.s F.k + 8) (j : WorkItem)
    (hr : j.base.room = F.room) (hs : j.size = x.A.card)
    (hw : j.weight = x.A.card ^ 2 * x.occupied.card ^ 2)
    (he : j.answer = tag ++ profile F.S.base (x.fixedPlan hm)) :
    Tree.Correct WorkItem.system j (x.fixedFork hm ha tag) := by
  refine ⟨hr.ge,hr.ge,(x.tag_bound _ tag ht).trans hr.ge,(x.sum _).trans hs.symm,
    (x.fixed_weight ha).trans hw.ge,?_⟩
  change j.answer = _
  rw [he,fixedPlan,Label.Input.fixed,dite_eq_right (by omega : ¬x.A.card = 1)]
  dsimp only
  rw [LabelScheme.grouped,← List.append_assoc]
  rfl

end Parcel

namespace WorkItem

variable (j : WorkItem)

theorem cluster_correct (hf : ¬j.fixed = true) (hc : 2 ≤ j.part.occupied.card) :
    Tree.Correct system j (j.part.clusterFork hc) := by
  let x := j.part
  let y := x.clusterPart hc
  let b := (x.clusterCut hc).lift j.base.P
  have h := x.refine_bound (x.clusterCap hc) x.clusterLimit
  refine ⟨le_rfl,le_rfl,y.tag_bound b _ h,x.sum b,x.cluster_weight hc,?_⟩
  change j.answer = _
  have hs : ¬(j.part.A.image j.base.P.parent).card ≤ 1 := Nat.not_le_of_lt hc
  rw [answer,dite_eq_right hf,Parcel.clusterPlan,Label.Input.clustersOn,dite_eq_right hs]
  dsimp only [Label.Input.step]
  erw [LabelScheme.refined]
  rw [LabelScheme.grouped,← List.append_assoc]
  rfl

theorem point_correct (hf : ¬j.fixed = true) (hc : j.part.occupied.card ≤ 1)
    (ha : 2 ≤ j.part.A.card) (ht : j.part.A.card ≤ j.base.threshold) :
    Tree.Correct system j (j.part.pointFork ha) := by
  let x := j.part
  let y := x.pointPart ha
  let b := x.fixedCut ha
  let hb : Preserves j.base.ρ y.M b.part := inf_le_right
  let l := y.low b hb
  let r := y.high b hb
  have h := x.refine_bound (x.pointCap ha) (x.pointLimit hc ht)
  refine ⟨le_rfl,le_rfl,y.tag_bound b _ h,x.sum b,x.fixed_weight ha,?_⟩
  have lo : l.A ⊆ x.A := Finset.sdiff_subset
  have hi : r.A ⊆ x.A := b.sub
  have el := l.points_eq ((x.occupied_sub lo).trans hc) ((Finset.card_le_card lo).trans ht)
  have er := r.points_eq ((x.occupied_sub hi).trans hc) ((Finset.card_le_card hi).trans ht)
  change j.answer = (x.refineTag (x.pointCap ha) ++ y.groupTag b) ++
    pair (profile j.base.S.base l.clusterPlan) (profile j.base.S.base r.clusterPlan)
  rw [answer,dite_eq_right hf,j.part.points_eq hc ht,el,er,Label.Input.points,
    dite_eq_right (by omega : ¬j.part.A.card = 1)]
  dsimp only [Label.Input.step]
  erw [LabelScheme.refined]
  rw [LabelScheme.grouped,← List.append_assoc]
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
        split
        · rename_i ht
          exact j.point_correct hf hc ha ht
        · rename_i ht
          apply (j.part.localPart hc ht).fixed_correct (j.part.locked hc ht) ha _
            (j.part.refine_bound _ j.base.tuples) j rfl rfl rfl
          rw [answer,dite_eq_right hf]
          exact j.part.listed_eq hc ha ht
      · rename_i hc
        exact j.cluster_correct hf (Nat.lt_of_not_ge hc)

theorem valid : Tree.Valid system :=
  ⟨fun i => i.part.ha,fun i => i.part.mass_pos,key_bound,correct⟩

end WorkItem


end GI.Quartic.TableRAM.Primitive.Labelled.Plan

