module

public import GIMachine.First.Quartic.LabelStack.Batch
public import Isomorphism.First.Quartic.LabelStack.Machine
public import Isomorphism.First.Quartic.LabelStack.Branch
public import Isomorphism.First.Quartic.Terminal.Scan

@[expose] public section

/-!
# Effective transitions of the label scanner

The two externally supplied local calculations start a node and
finish a batch. All other instructions are implemented here by word
formulas. In particular the caller supplies no adaptive stack oracle.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First GI.RAM.First.Labels GI.RAM.Formula
open GI.RAM.First.Quartic.LabelStack

variable {E F : Instructions}

theorem Effective.choose (h : Effective E) (g : Effective F) :
    Effective (fun B => branch (E B) (F B)) := by
  intro ι B x a l valid
  let flag := fun i => (x i).headD false
  have split (i : ι) : flag i :: (x i).tail = x i := by
    have hi := valid i
    unfold flag
    cases h : x i with
    | nil => rw [h] at hi; exact (show False from hi).elim
    | cons => rfl
  refine Run.congr (x := fun i => flag i :: (x i).tail) (Run.onFlag flag ?_ ?_)
    split (fun _ => rfl) (fun _ => rfl)
  · apply h
    rintro ⟨i,hi⟩
    have e := split i
    rw [hi] at e
    have v := valid i
    rw [← e] at v
    exact v
  · apply g
    rintro ⟨i,hi⟩
    have e := split i
    rw [hi] at e
    have v := valid i
    rw [← e] at v
    exact v

theorem Effective.finish (h : Effective F) :
    Effective (fun B => completed (F B)) := by
  intro ι B x j l good
  choose s v a hx hr using good
  apply (h B (fun i => pair (s i) (a i)) j l hr).after
  rw [funext hx]
  intro _ _ _ hu
  obtain ⟨hs,ht⟩ := readPair hu
  exact writePair hs (readPair (readPair ht).2).1

theorem effective_waiting : Effective (fun _ => waiting) := by
  intro ι B x j l good
  choose s v a y r hx hj hl using good
  rw [funext hx,funext hj,funext hl]
  apply Run.basic
  intro _ _ _ hu
  obtain ⟨hs,ht⟩ := readPair hu
  obtain ⟨hv,hu⟩ := readPair ht
  obtain ⟨ha,hu⟩ := readPair hu
  obtain ⟨hy,hr⟩ := readPair hu
  have hc := writePair hs (writePair hv (writePair ha hr))
  have hk := Listed.Pack.frame_word hc
  have hm := (Word.const _ [true,true,true]).append hk
  have hb := (Word.const _ [true,true,true,false,false]).append (hv.append hy)
  exact (Word.bit _ true).append ((Listed.Pack.frame_word hm).append hb)

theorem effective_returning : Effective (fun _ => returning) := by
  intro ι B x j l good
  choose s v a r z hx hj hl using good
  rw [funext hx,funext hj,funext hl]
  apply Run.basic
  intro _ _ _ hu
  have full := ((Word.bit _ true).append hu).congr (fun _ => stash_bit ..)
  obtain ⟨hc,hz⟩ := readPair full
  obtain ⟨hs,ht⟩ := readPair hc
  obtain ⟨hv,hz'⟩ := readPair ht
  obtain ⟨ha,hr⟩ := readPair hz'
  have h := writePair hs (writePair hv (writePair (ha.append (Listed.Pack.frame_word hz)) hr))
  exact (Word.const _ [false,true,true,true,false,true]).append
    (Run.Scan.flagged (Num.const _ 0) hr.length h)

theorem Effective.scanner (h : Effective E) (g : Effective F) :
    Effective (fun B => GI.RAM.First.Quartic.LabelStack.scanner (E B) (F B)) :=
  by
    unfold GI.RAM.First.Quartic.LabelStack.scanner
    apply Effective.choose
    · exact @effective_returning
    apply Effective.choose
    · apply Effective.choose
      · exact @effective_waiting
      apply Effective.finish
      exact @g
    exact @h

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
