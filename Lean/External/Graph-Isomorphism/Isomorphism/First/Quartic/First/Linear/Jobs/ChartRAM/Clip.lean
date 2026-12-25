module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flags
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Columns

@[expose] public section

/-!
# A formula for every clip on a direct chart

The action on the original chart may have an invisible subgroup. The
two-column lift performs the very same sift as the semantic definition
and thus returns its exact representative on the cover.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image

def Query.view (q : Query) (h : q.MaskSpec) : Atom.View where
  G := q.H
  X := Fin q.n
  eqG := q.C.view.faithful.decidableEq
  D := q.C.view
  n := q.n
  e := Equiv.refl _
  order := by simp [h.order]

variable {α : Type} {Γ : Context α} {X : α → Query}

theorem Data.clip (h : Data Γ X) (hs : ∀ a, (X a).MaskSpec)
    (b : ∀ a, (X a).I → Bool) (hb : Word Γ (fun a => (X a).C.rows.map (b a)))
    (x : ∀ a, (X a).H) (hx : Scan.Table Γ (fun a => (X a).cover (x a))) :
    Scan.Table Γ (fun a => (X a).cover ((X a).C.clip (b a) (x a))) := by
  let v := fun a => (X a).view (hs a)
  let s := fun a => (X a).masks (b a)
  let u := fun a => flags (X a).C.rows (X a).copies (b a)
  have len (a) : (u a).length = (X a).C.roots.length :=
    (flags_length _ _ _).trans (hs a).roots.symm
  have h₁ := masked_left (fun a => (X a).cover) (fun a => (X a).C.roots) u len
    h.degree h.roots (copy_flags _ b h.copies hb)
  have h₂ : PermList Γ (fun a => (s a).map fun g => (v a).act g.2) := by
    apply Word.congr h.roots
    intro a
    exact congrArg (Codec.permutation _).list.put (by
      dsimp only
      rw [Query.roots,← masked_right (u a) (X a).C.roots (len a), List.map_map]; rfl)
  apply Word.congr (paired_lift v v s h.degree h.degree h₁ h₂ x hx)
  intro a
  exact congrArg (fun g => (Codec.permutation (X a).n).put ((X a).cover g))
    ((hs a).clip (b a) (x a)).symm

end GI.Quartic.Large.Linear.Jobs.ChartRAM

