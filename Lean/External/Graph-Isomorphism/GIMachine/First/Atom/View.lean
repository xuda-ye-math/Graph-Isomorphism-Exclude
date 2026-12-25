module

public import GIMachine.First.Image.Lists
public import GITheory.Group.Services.Search.Atom

@[expose] public section

/-!
# Ordered faithful domains for the atom routine

A view records the point numbering used by a concrete permutation list.
The numbering must follow the domain order exactly, so the searches
using first matches retain their choices after a change of coordinates.
-/

noncomputable section

namespace GI.RAM.First.Atom

open Formula GI.Service
open GI.Faithful (Perm)

structure View where
  G : Type
  X : Type
  [group : Group G]
  [eqG : DecidableEq G]
  [fin : Fintype X]
  [eqX : DecidableEq X]
  D : Domain G X
  n : ℕ
  e : X ≃ Fin n
  order : D.points.map e = List.finRange n

attribute [instance] View.group View.eqG View.fin View.eqX

namespace View

variable (v : View)

def act : v.G →* Perm v.n :=
  v.e.permCongrHom.toMonoidHom.comp v.D.ρ.toPerm

theorem faithful : Function.Injective v.act :=
  v.e.permCongrHom.injective.comp v.D.faithful

theorem size : Fintype.card v.X = v.n :=
  (Fintype.card_congr v.e).trans (Fintype.card_fin _)

theorem agrees (g : v.G) (x : v.X) :
    v.act g (v.e x) = v.e (v.D.ρ.toPerm g x) := by
  change v.e (v.D.ρ.toPerm g (v.e.symm (v.e x))) = _
  rw [Equiv.symm_apply_apply]

def restrict (S : Subgroup v.G) : View where
  G := S
  X := v.X
  D := v.D.restrict S
  n := v.n
  e := v.e
  order := v.order

theorem restrict_act (S : Subgroup v.G) :
    (v.restrict S).act = v.act.comp S.subtype := rfl

theorem reduce (s : List v.G) :
    (v.D.reduce s).map v.act = compressGenerators (s.map v.act) :=
  (Window.compress_map v.act v.faithful v.D.member_iff groupMember_spec s).symm

end View

def PieceComputer : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤),
    Num Γ (fun a => (v a).n) →
    Image.PermList Γ (fun a => (s a).map (v a).act) →
    Image.PermList Γ (fun a => ((v a).D.piece (s a) (hs a)).gens.map (v a).act)

end GI.RAM.First.Atom
