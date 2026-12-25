module

public import GITheory.Position.Batches.Recursive

@[expose] public section

/-!
# Cyclic subspaces for right actions

All operators have the row-vector multiplication order. In particular
the space at a vector consists of its images by the whole algebra,
including nonunits.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def evaluate (D : Subalgebra F (RowEnd F V)) (x : V) : D →ₗ[F] V where
  toFun a := a.val.unop x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def space (D : Subalgebra F (RowEnd F V)) (x : V) := (evaluate D x).range

def push (x : V) (p : (RowEnd F V)ˣ) : V := p.val.unop x

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {D E : Subalgebra F (RowEnd F V)} {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

theorem mem : y ∈ space D x ↔ ∃ a ∈ D, a.unop x = y := by
  rw [space,LinearMap.mem_range]
  exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,h⟩,fun ⟨v,hv,h⟩ => ⟨⟨v,hv⟩,h⟩⟩

theorem gen (D : Subalgebra F (RowEnd F V)) (x : V) : x ∈ space D x :=
  mem.mpr ⟨1,D.one_mem,rfl⟩

theorem include_space (h : D ≤ E) (x : V) : space D x ≤ space E x := by
  intro z hz
  obtain ⟨a,ha,he⟩ := mem.mp hz
  exact mem.mpr ⟨a,h ha,he⟩

theorem space_preserved (h : y ∈ space D x) (ha : a ∈ D) : a.unop y ∈ space D x := by
  obtain ⟨b,hb,rfl⟩ := mem.mp h
  exact mem.mpr ⟨b*a,D.mul_mem hb ha,rfl⟩

theorem space_le (h : y ∈ space D x) : space D y ≤ space D x := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem.mp hz
  exact space_preserved h ha

def extend (u : Dˣ) : (RowEnd F V)ˣ := Units.map D.val.toMonoidHom u

theorem extend_mem (u : Dˣ) : (extend u).val ∈ D := u.val.property

theorem smul_eq (u : Dˣ) (x : V) : op (u : D) • x = push x (extend u) := rfl

theorem push_mul (p q : (RowEnd F V)ˣ) (x : V) : push x (p*q) = push (push x p) q := rfl

@[simp] theorem push_one (x : V) : push x (1 : (RowEnd F V)ˣ) = x := rfl

@[simp] theorem push_inv (p : (RowEnd F V)ˣ) (x : V) : push (push x p) p⁻¹ = x := by
  rw [← push_mul,mul_inv_cancel,push_one]

@[simp] theorem inv_push (p : (RowEnd F V)ˣ) (x : V) : push (push x p⁻¹) p = x := by
  rw [← push_mul,inv_mul_cancel,push_one]

theorem swap (h : p.val * q.val = q.val * p.val) (x : V) :
    push (push x p) q = push (push x q) p :=
  congrArg (fun a : RowEnd F V => a.unop x) h

theorem unit_test [Module.Finite F D] : space D x = space D y ↔
    ∃ u : Dˣ, push x (extend u) = y := by
  have he (v z : V) : z ∈ space D v ↔ z ∈ Submodule.span Dᵐᵒᵖ {v} := by
    rw [mem,Submodule.mem_span_singleton]
    exact ⟨fun ⟨a,ha,h⟩ => ⟨op (⟨a,ha⟩ : D),h⟩,
      fun ⟨a,h⟩ => ⟨a.unop.val,a.unop.property,h⟩⟩
  rw [show (∃ u : Dˣ, push x (extend u) = y) ↔
    (Submodule.span Dᵐᵒᵖ {x} = Submodule.span Dᵐᵒᵖ {y}) from
      (cyclic_eq_iff_unit F x y).symm,SetLike.ext_iff,SetLike.ext_iff]
  simp only [he]

end GI.Auxiliary.Projection
