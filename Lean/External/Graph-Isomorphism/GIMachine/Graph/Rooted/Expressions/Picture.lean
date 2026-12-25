module

public import GIMachine.Graph.Rooted.Expressions.Domain
public import GIReduce.Graph.Rooted.Flags

@[expose] public section

/-!
# Compiling one layer in the original labels

The layer computation uses just the order, the current vertex mask and
the two-index adjacency function. Every derived expression is total on
natural numbers and admits further substitution.
-/

namespace GI.Graph.Rooted

open GI.RAM.Formula

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
variable {p : α → Picture} {i j : α → ℕ}

structure Picture.Computable (Γ : Context α) (p : α → Picture) : Prop where
  order : Num Γ (fun x => (p x).order)
  vertices : Num Γ.bind (fun z => (p z.1).old z.2)
  edges : Num Γ.bind.bind (fun z => (p z.1.1).adj z.1.2 z.2)

namespace Picture.Computable

theorem weaken (h : Picture.Computable Γ p) (u : Inclusion Γ Δ e) :
    Picture.Computable Δ (fun x => p (e x)) :=
  ⟨h.order.weaken u, h.vertices.weaken u.bind, h.edges.weaken u.bind.bind⟩

theorem lift (h : Picture.Computable Γ p) : Picture.Computable Γ.bind (fun z => p z.1) :=
  h.weaken (Inclusion.lift Γ)

theorem reindex (h : Picture.Computable Γ p) (r : β → α) :
    Picture.Computable (Γ.reindex r) (p ∘ r) :=
  h.weaken (e := r) ⟨fun k => k, fun _ _ => rfl⟩

theorem old (h : Picture.Computable Γ p) (hi : Num Γ i) :
    Num Γ (fun x => (p x).old (i x)) := h.vertices.subst hi

theorem adj (h : Picture.Computable Γ p) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => (p x).adj (i x) (j x)) := h.edges.subst₂ hi hj

theorem oldDomain (h : Picture.Computable Γ p) :
    Domain.Computable Γ (fun x => (p x).oldDomain) := ⟨h.order, h.vertices⟩

theorem neighbors (h : Picture.Computable Γ p) (hi : Num Γ i) :
    Domain.Computable Γ (fun x => (p x).neighbors (i x)) :=
  ⟨h.order, h.lift.adj hi.lift (Num.index Γ)⟩

theorem parents (h : Picture.Computable Γ p) (hj : Num Γ j) :
    Domain.Computable Γ (fun x => (p x).parents (j x)) :=
  ⟨h.order, Num.iteEq h.vertices (Num.const _ 1) (h.lift.adj (Num.index Γ) hj.lift)
    (Num.const _ 0)⟩

theorem next (h : Picture.Computable Γ p) :
    Picture.Computable Γ (fun x => (p x).next) := by
  have count := (h.lift.parents (Num.index Γ)).size
  have extend := Num.iteEq count (Num.const _ 0) (Num.const _ 0) (Num.const _ 1)
  exact ⟨h.order, Num.iteEq h.vertices (Num.const _ 1) (Num.const _ 1) extend, h.edges⟩

theorem fresh (h : Picture.Computable Γ p) :
    Domain.Computable Γ (fun x => (p x).fresh) :=
  ⟨h.order, Num.iteEq h.vertices (Num.const _ 1) (Num.const _ 0) h.next.vertices⟩

theorem fiber (h : Picture.Computable Γ p) (hi : Num Γ i) :
    Domain.Computable Γ (fun x => (p x).fiber (i x)) :=
  ⟨h.order, Num.iteEq h.vertices (Num.const _ 1) (Num.const _ 0) (h.neighbors hi).bits⟩

theorem arcs (h : Picture.Computable Γ p) :
    Domain.Computable Γ (fun x => (p x).arcs) := by
  have r := row_num h.order.lift (Num.index Γ)
  have c := col_num h.order.lift (Num.index Γ)
  have bit := (h.lift.fiber r).mask c
  exact ⟨h.order.mul h.order, Num.iteEq (h.lift.old r) (Num.const _ 1) bit (Num.const _ 0)⟩

theorem source (h : Picture.Computable Γ p) (hi : Num Γ i) :
    Num Γ (fun x => (p x).source (i x)) :=
  row_num h.order (h.arcs.select hi)

theorem target (h : Picture.Computable Γ p) (hi : Num Γ i) :
    Num Γ (fun x => (p x).target (i x)) :=
  col_num h.order (h.arcs.select hi)

theorem representative (h : Picture.Computable Γ p) (hj : Num Γ j) :
    Num Γ (fun x => (p x).representative (j x)) :=
  h.arcs.rank (cell_num h.order ((h.parents hj).select (Num.const _ 0)) hj)

end Picture.Computable
end GI.Graph.Rooted
