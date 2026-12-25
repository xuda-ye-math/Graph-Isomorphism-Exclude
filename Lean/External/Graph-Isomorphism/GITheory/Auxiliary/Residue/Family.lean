module

public import GITheory.Auxiliary.Residue.NormalSpan
public import GITheory.Auxiliary.Common.Preimage

@[expose] public section

/-!
# Unit families modulo a coefficient algebra

Each group element has a specified lift. Products are coherent
modulo left corrections. This represents the second side by the
inverse of its original unit, so both families multiply in the
same order. The target equation is p = v u.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

structure Family (F G M : Type*) [Field F] [Group G] [Ring M] [Algebra F M] where
  coeff : Subalgebra F M
  lift : G → Mˣ
  normal : ∀ g, Normalizes coeff (lift g)
  one : (lift 1).val ∈ coeff
  factor : ∀ g h, (lift g * lift h * (lift (g*h))⁻¹).val ∈ coeff

namespace Family

variable (E : Family F G M)

def allows (g : G) (u : Mˣ) := (u * (E.lift g)⁻¹).val ∈ E.coeff

theorem base (g : G) : E.allows g (E.lift g) := by
  rw [allows,mul_inv_cancel]
  exact E.coeff.one_mem

theorem correct {a : Mˣ} (ha : a.val ∈ E.coeff) (g : G) : E.allows g (a*E.lift g) := by
  rwa [allows,mul_inv_cancel_right]

theorem iff_unit (g : G) (u : Mˣ) :
    E.allows g u ↔ ∃ a : Mˣ, a.val ∈ E.coeff ∧ a * E.lift g = u :=
  ⟨fun h => ⟨_,h,inv_mul_cancel_right _ _⟩,fun ⟨_,ha,he⟩ => he ▸ E.correct ha g⟩

def reindex (f : H →* G) : Family F H M where
  coeff := E.coeff
  lift h := E.lift (f h)
  normal h := E.normal (f h)
  one := by rw [map_one]; exact E.one
  factor g h := by rw [map_mul]; exact E.factor _ _

variable {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W)

theorem image_normal {C : Subalgebra F M} {u : Mˣ} (h : Normalizes C u) :
    Normalizes (C.map π) (Units.map π.toMonoidHom u) := by
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,h.forward _ ha,by rw [map_mul,map_mul]; rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,h.backward _ ha,by rw [map_mul,map_mul]; rfl⟩

def map : Family F G W where
  coeff := E.coeff.map π
  lift g := Units.map π.toMonoidHom (E.lift g)
  normal g := image_normal π (E.normal g)
  one := ⟨_,E.one,rfl⟩
  factor g h := ⟨_,E.factor g h,by
    rw [Units.val_mul,Units.val_mul,map_mul,map_mul]
    rfl⟩

theorem preserves {g : G} {u : Mˣ} (h : E.allows g u) :
    (E.map π).allows g (Units.map π.toMonoidHom u) :=
  ⟨_,h,by rw [Units.val_mul,map_mul]; rfl⟩

end Family

theorem Spanning.image {C : Subalgebra F M} (h : Spanning C)
    {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W) (hs : Function.Surjective π) :
    Spanning (C.map π) := by
  apply top_unique
  have ht : Submodule.span F (translates C) ≤
      (Submodule.span F (translates (C.map π))).comap π.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,u,hu,rfl⟩
    exact Submodule.subset_span ⟨⟨π a.val,⟨_,a.property,rfl⟩⟩,_,Family.image_normal π hu,
      (map_mul π a.val u.val).symm⟩
  rintro y _
  obtain ⟨x,rfl⟩ := hs y
  exact ht (h.ge (Submodule.mem_top (x := x)))

end GI.Auxiliary.Residue
