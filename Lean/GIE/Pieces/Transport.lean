module

public import GIE.Pieces.Cut

@[expose] public section

/-! # Transporting connected components without transporting their least elements -/

noncomputable section
namespace GIE.Pieces.Cut

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

variable {A B : Cut n} {p q : Maps n} {x y i j : Fin n}

theorem extend {U V : Mark n} (e : Subtype V ≃ Subtype U) :
    ∃ w : Maps n, MapsTo U V w ∧ ∀ x : Subtype V, w x = (e x).val := by
  classical
  have h (x : Subtype V) : e.extendSubtype x = (e x).val :=
    e.extendSubtype_apply_of_mem x x.property
  refine ⟨e.extendSubtype,?_,h⟩
  intro x
  constructor
  · intro u
    let z : Subtype U := ⟨_,u⟩
    have a : (e.symm z).val = x := e.extendSubtype.injective
      ((h _).trans (congrArg Subtype.val (e.apply_symm_apply z)))
    exact a ▸ (e.symm z).property
  · intro v
    rw [h ⟨x,v⟩]
    exact (e _).property

structure Transport (A B : Cut n) (p : Maps n) : Prop where
  iso : A.piece.Iso B.piece p
  core : MapsTo A.core B.core p

namespace Transport

theorem symm (h : Transport A B p) : Transport B A p⁻¹ := ⟨h.iso.symm,h.core.symm⟩

theorem rest (h : Transport A B p) : MapsTo A.rest B.rest p :=
  fun x => and_congr (h.iso.inside x) (not_congr (h.core x))

theorem joined (h : Transport A B p) (l : B.joined x y) : A.joined (p x) (p y) :=
  Relation.ReflTransGen.lift (p := A.edge) (r := B.edge) p
    (fun a b u => ⟨(h.rest a).mpr u.1,(h.rest b).mpr u.2.1,
      (h.iso.edge a b u.1.1 u.2.1.1).mpr u.2.2⟩) x y l

theorem joined_iff (h : Transport A B p) : A.joined (p x) (p y) ↔ B.joined x y :=
  ⟨fun l => by simpa using h.symm.joined l,h.joined⟩

def names (h : Transport A B p) : Subtype B.first ≃ Subtype A.first where
  toFun j := ⟨_,owner ((h.rest j).mpr j.2.1)⟩
  invFun i := ⟨_,owner ((h.symm.rest i).mpr i.2.1)⟩
  left_inv j := by
    apply Subtype.ext
    have a := h.symm.joined (A.joins (p j))
    simp at a
    exact a.tag_eq.symm.trans j.2.2
  right_inv i := by
    apply Subtype.ext
    have a := h.joined (B.joins (p⁻¹ i))
    simp at a
    exact a.tag_eq.symm.trans i.2.2

theorem field (h : Transport A B p) (u : B.first j) :
    MapsTo (A.field (A.tag (p j))) (B.field j) p := by
  intro x
  change (A.rest _ ∧ A.tag (p x) = A.tag (p j)) ↔ B.rest x ∧ B.tag x = j
  rw [h.rest,tag_eq,h.joined_iff,← tag_eq,u.2]

theorem rim (h : Transport A B p) (u : B.first j) :
    MapsTo (A.rim (A.tag (p j))) (B.rim j) p := by
  intro x
  rw [Cut.rim,Cut.rim,h.core]
  apply and_congr_right
  intro c
  constructor
  · rintro ⟨y,a,z⟩
    obtain ⟨w,rfl⟩ := p.surjective y
    have e := (h.field u w).mp a
    exact ⟨w,e,(h.iso.edge x w (B.sub x c) e.1.1).mp z⟩
  · rintro ⟨y,a,z⟩
    exact ⟨p y,(h.field u y).mpr a,(h.iso.edge x y (B.sub x c) a.1.1).mpr z⟩

theorem child (h : Transport A B p) (u : B.first j) :
    (A.child (A.tag (p j))).Iso (B.child j) p :=
  ⟨fun x => or_congr (h.field u x) (h.rim u x),h.rim u,
    fun x v => h.iso.color x (B.child_inside j x v),
    fun x y v w => h.iso.edge x y (B.child_inside j x v) (B.child_inside j y w)⟩

theorem permute (h : Transport A B p) :
    ∃ u : Maps n, MapsTo A.first B.first u ∧
      ∀ j, B.first j → (A.child (u j)).Iso (B.child j) p := by
  obtain ⟨u,e,l⟩ := extend h.names
  refine ⟨u,e,fun j hj => ?_⟩
  rw [show u j = A.tag (p j) from l ⟨j,hj⟩]
  exact h.child hj

end Transport

end GIE.Pieces.Cut
