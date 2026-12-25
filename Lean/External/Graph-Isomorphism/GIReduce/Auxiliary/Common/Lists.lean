module

public import GIReduce.Auxiliary.Common.Endpoint

@[expose] public section

/-!
# Short lists for common subalgebras

Intersections are computed by reducing the first list against the
second. Passing to the opposite algebra keeps the length unchanged.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M]

structure Rows (C : Subalgebra F M) (t : ℕ) where
  list : List M
  span : rowSpan F list = C.toSubmodule
  short : list.length ≤ t

namespace Rows

variable {C D : Subalgebra F M} {t : ℕ}

def turn (a : Rows C t) : Rows C.op t where
  list := a.list.map (opLinearEquiv F).toLinearMap
  short := by rw [List.length_map]; exact a.short
  span := by
    rw [row_span_map,a.span]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · exact fun hy => ⟨y.unop,hy,rfl⟩

def back {E : Subalgebra F Mᵐᵒᵖ} (a : Rows E t) : Rows E.unop t where
  list := a.list.map (opLinearEquiv F).symm.toLinearMap
  short := by rw [List.length_map]; exact a.short
  span := by
    rw [row_span_map,a.span]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · exact fun hy => ⟨op y,hy,rfl⟩

def top (b : Basis (Fin t) F M) : Rows (⊤ : Subalgebra F M) t where
  list := (List.finRange t).map b
  span := rowSpan_basis b
  short := by simp

def meet [DecidableEq F] (a : Rows C t) (b : Rows D t) (d : Basis (Fin t) F M) :
    Rows (C ⊓ D) t where
  list := Fiber.slice (Coordinates.fromBasis d) LinearMap.id b.list a.list
  span := by
    rw [Fiber.slice_span,a.span,b.span]
    rfl
  short := by rw [Fiber.slice,kernelRows_length]; exact a.short

end Rows

end GI.Auxiliary.Common
