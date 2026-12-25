module

public import Isomorphism.LogSquared.TupleRAM.Strict

@[expose] public section

/-! # Lookup by the retained position in the original tuple -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay ModelPlay Star.Residual CosetPlay
variable {a : α → Deck} {φ : ∀ i, (q i).d.G →* (a i).G}

structure Path (p : Quest) (b : Deck) (f : p.d.G →* b.G) (l : List (Link b.G)) : Prop where
  ordered : l = (positions p b f).map (edge p b f)

namespace Path
variable {p : Quest} {b : Deck} {f : p.d.G →* b.G} {l : List (Link b.G)} (h : Path p b f l)
include h

theorem length : (positions p b f).length = l.length :=
  (List.length_map _).symm.trans (congrArg List.length h.ordered.symm)

omit h in
abbrev original (w : Path p b f l) (j : Fin l.length) :=
  (positions p b f).get (Fin.cast w.length.symm j)

theorem read (j : Fin l.length) : l.get j = edge p b f (h.original j) := by
  have r := congrArg (fun z : List (Link b.G) => z[j.val]?) h.ordered
  rw [List.getElem?_eq_getElem j.isLt,List.getElem?_map,
    List.getElem?_eq_getElem (show j.val < (positions p b f).length by rw [h.length]; exact j.isLt),
    Option.map_some] at r
  exact Option.some.inj r

end Path

variable {l : ∀ i, List (Link (a i).G)} (w : Mapped Γ q a φ)
    (p : ∀ i, Path (q i) (a i) (φ i) (l i))
    (j : ∀ i, Fin (l i).length) (hj : Num Γ (fun i => (j i).val))

include w p
theorem depth : Num Γ (fun i => (l i).length) :=
  (indices w).count.congr fun i => (p i).length

include hj
theorem position : Num Γ (fun i => ((p i).original (j i)).val) :=
  ((indices w).get (fun i => Fin.cast (p i).length.symm (j i)) hj).headField.congr
    fun _ => field_zero _ _

theorem endpoints {y : ∀ i, (a i).G} (h : Mark Γ a y) :
    Num Γ (fun i => bit (y i ∈ ((l i).get (j i)).low.group)) ∧
    Num Γ (fun i => bit (y i ∈ ((l i).get (j i)).high.group)) := by
  have t := position w p j hj
  exact ⟨(low w t h).congr fun i => by rw [(p i).read],
    (high w t h).congr fun i => by rw [(p i).read]⟩

end GI.LogSquared.Wide.Wire.TuplePlay
end
