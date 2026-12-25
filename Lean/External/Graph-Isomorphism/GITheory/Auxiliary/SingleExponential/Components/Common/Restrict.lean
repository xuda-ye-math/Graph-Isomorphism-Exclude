module

public import GITheory.Auxiliary.SingleExponential.Components.Common.Normal

@[expose] public section

/-!
# Passing to a strict subalgebra on a successful common test

Once the generator tests and the identity transfer succeed, every
label has a source representative. Their products, identities and
changes of representative are valid modulo the joint algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators

variable {F G W Z : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {B : Family F G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c)

def group : Subgroup G where
  carrier := {g | ∃ p, Source D g p}
  one_mem' := ⟨_,Source.one D⟩
  mul_mem' := by
    rintro _ _ ⟨_,a⟩ ⟨_,b⟩
    exact ⟨_,a.mul b⟩
  inv_mem' := by
    rintro _ ⟨_,a⟩
    exact ⟨_,a.inv⟩

theorem every (l : List G) (hl : listGroup l = ⊤)
    (e : ∀ g ∈ l, ∃ p, Source D g p) (g : G) : ∃ p, Source D g p := by
  have h : listGroup l ≤ group D := (Subgroup.closure_le _).mpr fun g => e g
  rw [hl] at h
  exact h (Subgroup.mem_top g)

structure Complete where
  lift : G → Wˣ
  source : ∀ g, Source D g (lift g)
  shift : Wˣ
  target : Target D 1 shift

namespace Complete

variable {D} (s : Complete D)

def next : Family F G W where
  coeff := algebra D
  lift := s.lift
  normal g := (s.source g).normal
  one := by simpa using (s.source 1).ratio (Source.one D)
  factor g h := ((s.source g).mul (s.source h)).ratio (s.source _)

theorem restrict (g : G) (p : Wˣ) (hp : s.next.allows g p) : B.allows g p := by
  have h : (p * (s.lift g)⁻¹).val ∈ B.coeff := inside D hp
  have ht := (B.left ((B.one_iff _).mpr h)).mpr (s.source g).allowed
  rwa [inv_mul_cancel_right] at ht

theorem source_pass {g : G} {p : Wˣ} (a : Source D g p) : s.next.allows g p :=
  a.ratio (s.source g)

theorem target_pass {g : G} {p : Wˣ} (a : Target D g p) :
    s.next.allows g (p*s.shift⁻¹) := by
  have v : Target D g (s.lift g * s.shift) := by
    simpa using (s.source g).target s.target
  have h := a.ratio v
  rw [mul_inv_rev,← mul_assoc] at h
  exact h

def side (z : Z) {src tgt : G → Wˣ → Prop}
    (h : ∀ g p, src g p → Source D g p)
    (e : ∀ g p, tgt g p → Target D g p) : Side B src tgt where
  next := s.next
  lt := strict D z
  restrict := s.restrict
  shift := s.shift
  one := s.target.allowed
  source g p a := s.source_pass (h g p a)
  target g p a := s.target_pass (e g p a)

end Complete

end GI.Auxiliary.SingleExponential.Components.Common

namespace GI.Auxiliary.SingleExponential.Components.Demand

open GI.Auxiliary.Residue Ideals Aggregate

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W}

def right {A : Demand P R x y .right} (s : Common.Complete A.rules) : Right P R x y :=
  s.side A.first (fun _ _ ⟨_,h⟩ => ⟨h.right,A.source h⟩)
    (fun _ _ ⟨_,h⟩ => ⟨h.right,A.target h⟩)

def left {A : Demand P R x y .left} (s : Common.Complete A.rules) : Left P R x y :=
  s.side A.first (fun _ _ ⟨_,h⟩ => ⟨h.left,A.source h⟩)
    (fun _ _ ⟨_,h⟩ => ⟨h.left,A.target h⟩)

end GI.Auxiliary.SingleExponential.Components.Demand
