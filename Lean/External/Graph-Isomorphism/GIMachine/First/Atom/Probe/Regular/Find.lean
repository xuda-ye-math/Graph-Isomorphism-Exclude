module

public import GIMachine.First.Atom.Probe.Lists
public import GIMachine.First.Atom.Probe.Regular.Test

@[expose] public section

/-!
# First successful regular candidate

Evaluate the test at each supplied candidate and retain the first success
in the original order. An empty list encodes the absence of a witness.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe.Regular

open Formula Image

theorem find {α : Type} {Γ : Context α} (v : α → View)
    (s terms : ∀ a, List (v a).G)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (terms a).map (v a).act)) :
    PermList Γ (fun a => ((terms a).find? fun g => decide (g ≠ 1 ∧
      (v a).D.order ((v a).D.normal (s a) [g]) ≤ Fintype.card (v a).X)).toList.map (v a).act) := by
  let k := fun a => (terms a).length
  refine Probe.find v terms (fun a g => decide (g ≠ 1 ∧
    (v a).D.order ((v a).D.normal (s a) [g]) ≤ Fintype.card (v a).X)) hn ht ?_
  apply (test (Γ := Γ.bindFin k) (fun z => v z.1) (fun z => s z.1)
    (fun z => (terms z.1).get z.2) (hn.liftFin k) (hs.liftFin k) (Probe.read v terms hn ht)).congr
  intro z
  rw [decide_eq_true_eq]

end GI.RAM.First.Atom.Probe.Regular
