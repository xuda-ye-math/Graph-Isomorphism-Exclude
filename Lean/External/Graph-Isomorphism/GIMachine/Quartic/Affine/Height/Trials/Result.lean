module

public import GIMachine.Quartic.Affine.Height.Trials.Run
public import GIMachine.Quartic.Affine.Height.Trials.Transition

@[expose] public section

/-!
# Uniform alternating trials without a recognition promise

After at most the original degree bound many steps, the surviving
problem is either rejected or small enough to list. The terminal
reply already uses the permutation numbering of the initial problem.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image Atom GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart.Locate (listing_num order_num)
open Trial

namespace Trial.Node

variable {α : Type} {Γ : Context α} (f : α → Node)

theorem list_word (h : ∀ a, (f a).enumerate)
    (hn : Num Γ (fun a => (f a).v.n)) (hw : Word Γ (fun a => (f a).word)) :
    Word Γ (fun a => (f a).answer) := by
  let v := fun a => (f a).v
  let s := fun a => (f a).s
  let cap := fun a => listingBound (f a).k (v a).n
  have hg := generators f hw
  have hc := listing_num (fuel f hw) hn
  have size := order_num v s cap hn hg hc (fun a => (f a).affordable (h a))
  have out := Probe.Regular.elements v s (fun a => (v a).D.order (s a)) hn hg size
    (fun a => ((v a).D.order_eq (s a)).ge)
  exact Word.congr out fun a => ((f a).listed (h a)).symm

theorem finish (order : Orders) (stop : ∀ a, ¬ (f a).descend)
    (hn : Num Γ (fun a => (f a).v.n)) (hw : Word Γ (fun a => (f a).word)) :
    Word Γ (fun a => (f a).answer) := by
  have flag := (screen order f hn hw).2.1
  apply cases_word flag
  · let e := @Subtype.val α fun a => (f a).enumerate
    exact list_word (fun a => f (e a)) (fun a => a.property) (hn.reindex e) (hw.reindex e)
  · let e := @Subtype.val α fun a => ¬ (f a).enumerate
    apply Word.congr (PermList.empty (Γ := Γ.reindex e) (fun a => (f (e a)).v.n))
    exact fun a => ((f (e a)).rejected (stop (e a)) a.property).symm

end Trial.Node

theorem trials (order : Orders) : Trials := by
  intro α Γ v _ s hs k hn hg hk
  let f : α → Node := fun a => { v := v a, s := s a, hs := hs a, k := k a }
  let z := fun a => Node.advance^[k a] (f a)
  have start : Word Γ (fun a => (f a).word) := hk.put.append hg
  have terminal := Node.iterate order f hn start
  have size : Num Γ (fun a => (z a).v.n) :=
    hn.congr fun a => ((f a).fixed_degree (k a)).symm
  have out := Node.finish z order (fun a => (f a).settled _ le_rfl) size terminal
  exact out.congr fun a => (f a).restored (k a)

end GI.RAM.First.Quartic.Inflation.Affine.Height
