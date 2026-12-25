module

public import GIMachine.First.Image.Response
public import GIMachine.First.Image.Split
public import GIMachine.First.Atom.Finder

@[expose] public section

/-!
# One complete first-factor transition

The seed test, capped enumeration and final atom test are made on the
same visible generators. The price parameters influence the mathematical
cost components only. Neither parameter is supplied to the program.
-/

namespace GI.RAM.First.Image.Data

open Formula Tables Tables.Fixed

variable {α : Type} {Γ : Context α} {d k : α → ℕ}
    {x : (a : α) → ImageTask (d a) (k a)}
    {U : (a : α) → Node (x a)}

theorem large (h : Data Γ x) (hu : Given Γ x U) (hf : First.Atom.Finder)
    (r t : α → Rates) (hh : ∀ a, (Node.bot (x a)).Hard (U a)) :
    Given Γ x (fun a => response (r a) (t a) (U a) (hh a).strict) := by
  have ht := hf.find x U hh h.size hu
  exact given_congr (h.atom hu hh (fun a =>
    (Node.bot (x a)).findAtom (U a) (hh a).strict) ht)
    (fun a => response_large (r a) (t a) (U a) (hh a))

set_option maxHeartbeats 480000 in
theorem after_seeds (h : Data Γ x) (hu : Given Γ x U) (hf : First.Atom.Finder)
    (r t : α → Rates) (lt : ∀ a, (Node.bot (x a)).group < (U a).group)
    (miss : ∀ a, (Node.bot (x a)).find (U a) (U a).seeds = none) :
    Given Γ x (fun a => response (r a) (t a) (U a) (lt a)) := by
  let P := fun a => (Node.bot (x a)).width (U a) ≤ SplitWork.threshold (x a)
  apply given_cases (P := P) (h.small hu lt)
  · let e := @Subtype.val α P
    have run := (h.reindex e).exhaustive (U := fun z => U (e z)) (hu.reindex e)
      (fun z => lt (e z)) (fun z => z.property)
    exact given_congr run (fun z =>
      response_small (r z.val) (t z.val) _ (lt z.val) (miss z.val) z.property)
  · let e := @Subtype.val α (fun a => ¬P a)
    have run := (h.reindex e).large (U := fun z => U (e z)) (hu.reindex e) hf
      (fun z => r (e z)) (fun z => t (e z)) (fun z => hard (U (e z)) (lt (e z)) (miss (e z)) z.property)
    exact run

theorem next (h : Data Γ x) (hu : Given Γ x U) (hf : First.Atom.Finder)
    (r t : α → Rates) (lt : ∀ a, (Node.bot (x a)).group < (U a).group) :
    Given Γ x (fun a => response (r a) (t a) (U a) (lt a)) := by
  apply h.search hu (h.seeds hu)
  · exact fun a g hg => response_seed (r a) (t a) (U a) (lt a) g hg
  · let e := @Subtype.val α (fun a => (Node.bot (x a)).find (U a) (U a).seeds = none)
    have run := (h.reindex e).after_seeds (U := fun z => U (e z)) (hu.reindex e) hf
      (fun z => r (e z)) (fun z => t (e z)) (fun z => lt (e z)) (fun z => z.property)
    exact run

end GI.RAM.First.Image.Data
