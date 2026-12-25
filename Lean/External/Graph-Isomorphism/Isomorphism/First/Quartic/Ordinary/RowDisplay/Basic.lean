module

public import Isomorphism.First.Quartic.Ordinary.RowReturn.Sources

@[expose] public section

/-!
# A numbered row presentation as used by both restoration calls

A panel is an ordinary presentation with all its domains explicit.
The only data needed about the covering group are ordered lists of
permutations. Besides these lists we keep access to the owner map
and to the action of any visible element of the top group.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked

structure Panel where
  d : ℕ
  m : ℕ
  s : ℕ
  k : ℕ
  n : ℕ
  G : Type
  Q : Type
  [groupG : Group G]
  [groupQ : Group Q]
  x : Presented d m s k n G Q

attribute [instance] Panel.groupG Panel.groupQ

namespace Panel

variable (p : Panel)

abbrev grouped : Panel := {p with x := p.x.grouped}
abbrev side (A : p.x.Side) : Panel where
  d := p.d
  m := p.m
  s := p.s
  k := p.k
  n := p.n
  G := A.group
  Q := p.Q
  x := A.presented

abbrev u := p.x.cover
abbrev v := p.x.numbered.action
abbrev q := p.v.comp p.x.P.top
abbrev points := p.x.P.points
abbrev joint := (Presented.Side.joint p.x).comp (Presented.Side.image p.x)

structure Known {α : Type} (Γ : Formula.Context α) (p : α → Panel) : Prop where
  parameter : Num Γ (fun i => (p i).d)
  degree : Num Γ (fun i => (p i).m)
  topDegree : Num Γ (fun i => (p i).s)
  rows : Num Γ (fun i => (p i).k)
  marks : Num Γ (fun i => (p i).n)
  cover : PermList Γ (fun i => (p i).x.generators.map (p i).u)
  top : PermList Γ (fun i => (p i).x.generators.map (p i).q)
  numbered : PermList Γ (fun i => (p i).x.numbered.gens.map (p i).v)
  action : PermList Γ (fun i => (p i).x.generators.map (p i).points)
  ownerAt : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ j, Fin (p (e j)).n, Num Δ (fun j => (y j).val) →
      Num Δ (fun j => ((p (e j)).x.P.owner (y j)).val)
  rowAt : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ j, (p (e j)).Q, Scan.Table Δ (fun j => (p (e j)).v (g j)) →
      Scan.Table Δ (fun j => (p (e j)).x.P.rows (g j))

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} (h : Known Γ p)
include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Known Δ (fun j => p (e j)) := by
  refine ⟨h.parameter.weaken inc,h.degree.weaken inc,h.topDegree.weaken inc,
    h.rows.weaken inc,h.marks.weaken inc,Word.weaken h.cover inc,Word.weaken h.top inc,
    Word.weaken h.numbered inc,Word.weaken h.action inc,?_,?_⟩
  · intro γ Θ f nxt
    exact h.ownerAt (e := e ∘ f) ⟨nxt.port ∘ inc.port,
      fun i a => (nxt.value _ a).trans (inc.value i _)⟩
  intro γ Θ f nxt
  exact h.rowAt (e := e ∘ f) ⟨nxt.port ∘ inc.port,
    fun i a => (nxt.value _ a).trans (inc.value i _)⟩

theorem liftFin (n : α → ℕ) : Known (Γ.bindFin n) (fun j => p j.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem reindex {β : Type} (e : β → α) : Known (Γ.reindex e) (fun j => p (e j)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem owner (y : ∀ i, Fin (p i).n) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => ((p i).x.P.owner (y i)).val) :=
  h.ownerAt (e := id) ⟨id,fun _ _ => rfl⟩ y hy

theorem row (g : ∀ i, (p i).Q) (hg : Scan.Table Γ (fun i => (p i).v (g i))) :
    Scan.Table Γ (fun i => (p i).x.P.rows (g i)) :=
  h.rowAt (e := id) ⟨id,fun _ _ => rfl⟩ g hg

end Known
end Panel

end GI.Quartic.OrdinaryRAM.Regular.Rows

