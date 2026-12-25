module

public import Isomorphism.LogSquared.ClassRAM.Indices

@[expose] public section

/-! # Relating a strict link to the original two suffixes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay

variable {G : Type} [Group G] [DecidableEq G] (A : Star.Listing G) (x : G)

abbrev positions := selected A (action x) (points x A)
abbrev route := (positions A x).map (edgeAt (action x) (points x A))

structure Path (l : List (Link G)) : Prop where
  ordered : l = route A x

namespace Path
variable {A x} {l : List (Link G)} (h : Path A x l)
include h

theorem length : (positions A x).length = l.length :=
  (List.length_map _).symm.trans (congrArg List.length h.ordered.symm)

omit h in
abbrev original (w : Path A x l) (i : Fin l.length) :=
  (positions A x).get (Fin.cast w.length.symm i)

theorem read (i : Fin l.length) :
    l.get i = edgeAt (action x) (points x A) (h.original i) := by
  have r := congrArg (fun z : List (Link G) => z[i.val]?) h.ordered
  unfold route at r
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_map,
    List.getElem?_eq_getElem (show i.val < (positions A x).length by rw [h.length]; exact i.isLt),
    Option.map_some] at r
  exact Option.some.inj r

theorem limit (i : Fin l.length) : (h.original i).val < A.elements.length := by
  simpa only [points,List.length_map] using (h.original i).isLt

end Path

end GI.LogSquared.Wide.Wire.ClassPlay
end
