module

public import GIMachine.First.Affine.Chart.Locate.Loop
public import GIMachine.First.Affine.Chart.Locate.Run

@[expose] public section

/-!
# Compiling the recursive candidate list

The terminal group order is affordable. Its right regular orbit gives
exactly the service list in the prescribed order. No maps have to be
replayed on the way back because all restrictions used the original
point numbering.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image Atom GI.Tables.Fixed.Recognition

theorem Frame.finish {α : Type} {Γ : Context α} (f : α → Frame)
    (h : ∀ a, ¬ (f a).Big) (hn : Num Γ (fun a => (f a).v.n))
    (hw : Word Γ (fun a => (f a).word)) : Word Γ (fun a => (f a).answer) := by
  let v := fun a => (f a).v
  let s := fun a => (f a).s
  let c := fun a => listingBound (f a).d (v a).n
  let size := fun a => (v a).D.order (s a)
  have hg := Frame.generators f hw
  have hc := listing_num (Frame.bound_num f hw) hn
  have ho := order_num v s c hn hg hc (fun a => (f a).order_bound (h a))
  have l := Probe.Regular.elements v s size hn hg ho
    (fun a => ((v a).D.order_eq (s a)).ge)
  apply Word.congr l
  exact fun a => ((f a).answer_eq (h a)).symm

theorem candidate_lists (maximal : MaximalComputer) (stable : StableComputer)
    (branch : BranchComputer) : CandidatesComputer := by
  intro α Γ v s hs d hm hn hg hd
  let f := fun a => Frame.mk (v a) (s a) (hs a) (d a) (hm a)
  let z := fun a => Frame.advance^[d a] (f a)
  have start : Word Γ (fun a => (f a).word) := hd.put.append hg
  have run := Frame.run f maximal stable branch hn start
  have hz : Num Γ (fun a => (z a).v.n) :=
    hn.congr fun a => ((f a).unchanged (d a)).symm
  have h := Frame.finish z (fun a => (f a).settled _ le_rfl) hz run
  exact h.congr fun a => (f a).restored (d a)

end GI.RAM.First.Affine.Chart.Locate
