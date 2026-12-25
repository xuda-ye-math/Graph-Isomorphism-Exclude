module

public import GITheory.Auxiliary.SingleExponential.Components.Corner

@[expose] public section

/-!
# Transporting native simple factors

A change of algebra sending a central idempotent to another one restricts
directly to the corners, with their given scalar structures. No choice of
matrix coordinates or splitting field enters this map.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra Components

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    {i : Label A} {j : Label B} (e : A ≃ₐ[F] B) (h : e i.val = j.val)

def restrictCorner (h : e i.val = j.val) (x : Corner i) : Corner j := by
  refine ⟨e x.val, (Subsemigroup.mem_corner_iff j.property.1).mpr ?_⟩
  obtain ⟨hl,hr⟩ := (Subsemigroup.mem_corner_iff i.property.1).mp x.property
  rw [← h, ← map_mul, ← map_mul, hl, hr]
  exact ⟨rfl,rfl⟩

def transport (h : e i.val = j.val) : Corner i ≃ₐ[F] Corner j where
  toFun := restrictCorner e h
  invFun := restrictCorner e.symm (e.symm_apply_eq.mpr h.symm)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  commutes' r := Subtype.ext (show e (algebraMap F A r * i.val) = algebraMap F B r * j.val by
    rw [map_mul, e.commutes, h])

theorem transport_apply (x : Corner i) : (transport e h x).val = e x.val := rfl

theorem transport_project (x : A) :
    transport e h (project F i x) = project F j (e x) :=
  Subtype.ext (by rw [transport_apply, project_apply, project_apply, map_mul, h])

end GI.Auxiliary.SingleExponential.Operators
