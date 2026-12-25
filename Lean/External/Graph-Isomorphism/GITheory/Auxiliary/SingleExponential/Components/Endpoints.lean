module

public import GITheory.Auxiliary.SingleExponential.Components.Corner
public import GITheory.Auxiliary.SingleExponential.Components.Individual

@[expose] public section

/-!
# The homogeneous algebra of a rectangle

Project the entire linear solution space, including the singular
pairs. Multiplication by the two primitive idempotents leaves the
equation unchanged. Thus membership can equally be read as existence
of a matching coefficient in the other corner.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Endpoints

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    (P R : Family F G W) (x : W) (z : Address P R)

def coupled : Subalgebra F (R.coeff × P.coeff) where
  carrier := {t | t.1.val * cut P R z x = cut P R z x * t.2.val}
  mul_mem' {a b} ha hb := by
    change (a.1.val * b.1.val) * cut P R z x = cut P R z x * (a.2.val * b.2.val)
    rw [mul_assoc,hb,← mul_assoc,ha,mul_assoc]
  add_mem' {a b} ha hb := by
    change (a.1.val + b.1.val) * cut P R z x = cut P R z x * (a.2.val + b.2.val)
    rw [add_mul,mul_add,ha,hb]
  algebraMap_mem' c := Algebra.commutes c (cut P R z x)

def fst : R.coeff × P.coeff →ₐ[F] Corner z.1 :=
  (project F z.1).comp (AlgHom.fst F _ _)

def snd : R.coeff × P.coeff →ₐ[F] Corner z.2 :=
  (project F z.2).comp (AlgHom.snd F _ _)

def left : Subalgebra F (Corner z.1) := (coupled P R x z).map (fst P R z)
def right : Subalgebra F (Corner z.2) := (coupled P R x z).map (snd P R z)

def Full := ∀ z : Address P R, left P R x z = ⊤ ∧ right P R x z = ⊤

theorem left_cut : z.1.val.val * cut P R z x = cut P R z x := by
  rw [cut,← mul_assoc,← mul_assoc,show z.1.val.val * z.1.val.val = z.1.val.val from
    congrArg Subtype.val z.1.property.1.eq]

theorem right_cut : cut P R z x * z.2.val.val = cut P R z x := by
  rw [cut,mul_assoc _ z.2.val.val,show z.2.val.val * z.2.val.val = z.2.val.val from
    congrArg Subtype.val z.2.property.1.eq]

theorem left_project (b : R.coeff) :
    (project F z.1 b).val.val * cut P R z x = b.val * cut P R z x := by
  change b.val * z.1.val.val * _ = _
  rw [mul_assoc,left_cut]

theorem right_project (a : P.coeff) :
    cut P R z x * (project F z.2 a).val.val = cut P R z x * a.val := by
  rw [project_central]
  change _ * (z.2.val.val * a.val) = _
  rw [← mul_assoc,right_cut]

theorem fixed {A : Type*} [Ring A] [Algebra F A] (i : GI.FiniteAlgebra.Label A)
    (a : Corner i) : project F i a.val = a :=
  Subtype.ext ((Subsemigroup.mem_corner_iff i.property.1).mp a.property).2

theorem mem_left (b : Corner z.1) :
    b ∈ left P R x z ↔ ∃ a : Corner z.2, b.val.val * cut P R z x = cut P R z x * a.val.val := by
  constructor
  · rintro ⟨⟨v,u⟩,h,rfl⟩
    refine ⟨project F z.2 u,?_⟩
    change (project F z.1 v).val.val * _ = _
    rw [left_project,right_project]
    exact h
  · rintro ⟨a,h⟩
    exact ⟨(b.val,a.val),h,fixed (F := F) _ _⟩

theorem mem_right (a : Corner z.2) :
    a ∈ right P R x z ↔ ∃ b : Corner z.1, b.val.val * cut P R z x = cut P R z x * a.val.val := by
  constructor
  · rintro ⟨⟨v,u⟩,h,rfl⟩
    refine ⟨project F z.1 v,?_⟩
    change _ = _ * (project F z.2 u).val.val
    rw [left_project,right_project]
    exact h
  · rintro ⟨b,h⟩
    exact ⟨(b.val,a.val),h,fixed (F := F) _ _⟩

theorem zero (h : cut P R z x = 0) : left P R x z = ⊤ ∧ right P R x z = ⊤ := by
  constructor
  · exact top_unique fun b _ => (mem_left P R x z b).mpr ⟨0,by rw [h,mul_zero,zero_mul]⟩
  · exact top_unique fun a _ => (mem_right P R x z a).mpr ⟨0,by rw [h,mul_zero,zero_mul]⟩

end GI.Auxiliary.SingleExponential.Components.Endpoints
