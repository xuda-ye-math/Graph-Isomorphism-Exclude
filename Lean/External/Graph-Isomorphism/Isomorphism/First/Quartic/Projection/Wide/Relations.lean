module

public import GITheory.Bound.Cyclic.Cover
public import GIMachine.First.Atom.Prime.Power
public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# Reading the denominator of a power quotient

The quotient at level `j` uses the original permutation representation.
Only its denominator changes. Power every cyclic lift in the source
order and then append the original denominator list.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {d j : α → ℕ} {J : ∀ a, TopBase (d a)}

theorem relations (hn : Num Γ (fun a => (J a).degree))
    (hl : PermList Γ (fun a => (J a).cyclicLifts.map (J a).cover.group.subtype))
    (hr : PermList Γ (fun a => (J a).cover.relations.map (J a).cover.group.subtype))
    (hj : Num Γ j) :
    PermList Γ (fun a => ((J a).relations (j a)).map (J a).cover.group.subtype) := by
  have hp := hl.map (f := fun a x => x ^ j a)
    ((hl.entries hn).power (hn.liftFin _) (hj.liftFin _))
  apply Word.congr (hp.append hr)
  intro a
  simp only [TopBase.relations, List.map_append, List.map_map, Function.comp_def, map_pow]

end GI.RAM.QuarticProjection.Wide
