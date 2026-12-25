module

public import GIE.Pieces.Transport

@[expose] public section

/-! # Consistent local isomorphisms determine one bijection -/

noncomputable section
namespace GIE.Pieces.Cut

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

variable {A B : Cut n} {p q : Maps n} {x y i j : Fin n}

structure OnCore (A B : Cut n) (p : Maps n) : Prop where
  core : MapsTo A.core B.core p
  mark : MapsTo A.piece.mark B.piece.mark p
  color : ∀ x, B.core x → A.piece.color (p x) = B.piece.color x
  edge : ∀ x y, B.core x → B.core y →
    (A.piece.graph.Adj (p x) (p y) ↔ B.piece.graph.Adj x y)

theorem OnCore.symm (a : A.OnCore B p) : B.OnCore A p⁻¹ := by
  refine ⟨a.core.symm,a.mark.symm,?_,?_⟩
  · intro x h
    simpa using (a.color _ ((a.core.symm x).mpr h)).symm
  · intro x y h l
    simpa using (a.edge _ _ ((a.core.symm x).mpr h) ((a.core.symm y).mpr l)).symm

structure Patch (A B : Cut n) (p : Maps n) where
  base : A.OnCore B p
  u : Maps n
  active : MapsTo A.first B.first u
  f : Fin n → Maps n
  iso : ∀ j, B.first j → (A.child (u j)).Iso (B.child j) (f j)
  agree : ∀ j, B.first j → ∀ x, B.rim j x → f j x = p x

namespace Patch

variable (a : Patch A B p)

theorem field (v : B.first j) : MapsTo (A.field (a.u j)) (B.field j) (a.f j) := by
  rw [← child_interior,← child_interior]
  exact (a.iso _ v).interior

def symm : Patch B A p⁻¹ where
  base := a.base.symm
  u := a.u⁻¹
  active := a.active.symm
  f i := (a.f (a.u⁻¹ i))⁻¹
  iso i hi := by
    have h := (a.iso _ ((a.active.symm i).mpr hi)).symm
    simpa using h
  agree i hi x hx := by
    have v := (a.active.symm i).mpr hi
    have z := (a.iso _ v).mark.symm x
    simp only [child] at z
    have w : B.rim (a.u⁻¹ i) ((a.f (a.u⁻¹ i))⁻¹ x) := z.mpr (by simpa)
    apply p.injective
    rw [← a.agree _ v _ w]
    simp

open scoped Classical in
def image (x : Fin n) := if B.core x then p x else a.f (B.tag x) x

theorem core (u : B.core x) : a.image x = p x := by simp [image,u]

theorem outside (v : B.field j x) : a.image x = a.f j x := by simp [image,v.1.2,v.2]

theorem child (h : B.first j) (v : (B.child j).inside x) : a.image x = a.f j x := by
  rcases v with v|v
  · exact a.outside v
  · exact (a.core v.1).trans (a.agree _ h _ v).symm

theorem goes (v : B.field j x) : A.field (a.u j) (a.image x) := by
  rw [a.outside v]
  exact (a.field (field_live v) x).mpr v

theorem inside (u : B.piece.inside x) : A.piece.inside (a.image x) := by
  by_cases h : B.core x
  · rw [a.core h]
    exact A.sub _ ((a.base.core x).mpr h)
  · exact (a.goes (j := B.tag x) ⟨⟨u,h⟩,rfl⟩).1.1

theorem back (u : B.piece.inside x) : a.symm.image (a.image x) = x := by
  by_cases h : B.core x
  · rw [a.core h,a.symm.core ((a.base.core x).mpr h)]
    simp
  · have w : B.field (B.tag x) x := ⟨⟨u,h⟩,rfl⟩
    rw [a.symm.outside (a.goes w),a.outside w]
    simp [symm]

def onVertices : Subtype B.piece.inside ≃ Subtype A.piece.inside where
  toFun x := ⟨a.image x,a.inside x.property⟩
  invFun x := ⟨a.symm.image x,a.symm.inside x.property⟩
  left_inv x := Subtype.ext (a.back x.property)
  right_inv x := by
    apply Subtype.ext
    have h := a.symm.back x.property
    simpa [image,symm] using h

end Patch

end GIE.Pieces.Cut
