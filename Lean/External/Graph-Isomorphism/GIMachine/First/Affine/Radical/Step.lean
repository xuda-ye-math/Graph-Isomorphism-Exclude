module

public import GIMachine.First.Affine.Radical.Branch
public import GIMachine.First.Atom.GeneralFinder

@[expose] public section

/-!
# One pass of the radical walk

Inclusion of the common centralizer in the base is a test on visible
generators. Its failure gives a strict interval for the quotient atom
search. The normal closure of the returned atom supplies the candidate
upper node for the perfectness test.
-/

namespace GI.RAM.First.Affine.RadicalRun

open Formula GI.Tables GI.Tables.Fixed

variable {a : ℕ} {α : Type} {Γ : Context α} {d : α → ℕ}
    {x : ∀ i, ImageTask (d i) 10} (r : Rates)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hf : Atom.GeneralFinder) (hc : CentralizerComputer r aut)
    (hd : ∀ i, 5 ≤ d i) (s : ∀ i, Radical.State (x i) a)

include hf hc in
theorem strict (ht : ∀ i, (s i).base.group < (s i).current.group)
    (h : Data Γ x) (hk : Image.Given Γ x (fun i => (s i).current))
    (hb : Image.Given Γ x (fun i => (s i).base)) (hm : Word Γ (fun i => tail (s i))) :
    Word Γ (fun i => frame (next (locator r aut (hd i)) (s i))) := by
  have found := hf.find x (fun i => (s i).base) (fun i => (s i).current) ht h.size hb hk
  have hu : Image.Given Γ x (fun i => growth (s i) (ht i)) :=
    h.toData.grow hb (g := fun i => ((s i).base.findAtom (s i).current (ht i)).elem) found
  exact branch r aut hc hd s ht h hk hb hu hm

include hf hc in
theorem next_word (h : Data Γ x) (hw : Word Γ (fun i => frame (s i))) :
    Word Γ (fun i => frame (next (locator r aut (hd i)) (s i))) := by
  obtain ⟨hk,hb,hm⟩ := parts h.size hw
  let p := fun i => (s i).current.group ≤ (s i).base.group
  have test : Num Γ (fun i => Image.bit (p i)) := h.toData.included hk hb
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α p
    apply (hw.reindex e).congr
    intro j
    exact congrArg frame (stopped _ (s (e j)) j.property).symm
  · let e := @Subtype.val α (fun i => ¬p i)
    exact strict r aut hf hc (fun j => hd (e j)) (fun j => s (e j))
      (fun j => lt_of_le_not_ge (s (e j)).above j.property)
      (reindex h e) (hk.reindex e) (hb.reindex e) (hm.reindex e)

end GI.RAM.First.Affine.RadicalRun
