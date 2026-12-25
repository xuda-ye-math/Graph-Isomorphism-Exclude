module

public import GITheory.Auxiliary.SingleExponential.Operators.Direct

@[expose] public section

/-!
# Displaying native operators over a smaller field

Use the very same additive maps after restricting scalars. The
coefficient algebras retain all their native elements, so cyclic
spaces and the singular membership test do not change.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection

variable (k : Type*) [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]

def rowOver (f : RowEnd K V) : RowEnd k V := op (f.unop.restrictScalars k)

theorem rowOver_mul (a b : RowEnd K V) :
    rowOver k (a*b) = rowOver k a * rowOver k b := rfl

theorem rowOver_scalar (r : k) :
    rowOver k (algebraMap K (RowEnd K V) (algebraMap k K r)) =
      algebraMap k (RowEnd k V) r := by
  refine row_ext fun x => ?_
  exact IsScalarTower.algebraMap_smul K r x

def algebraOver (E : Subalgebra K (RowEnd K V)) : Subalgebra k (RowEnd k V) where
  carrier := rowOver k '' (E : Set (RowEnd K V))
  one_mem' := ⟨1,E.one_mem,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,E.mul_mem ha hb,rfl⟩
  zero_mem' := ⟨0,E.zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,E.add_mem ha hb,rfl⟩
  algebraMap_mem' r := ⟨_,E.algebraMap_mem (algebraMap k K r),rowOver_scalar (K := K) k r⟩

theorem space_over (E : Subalgebra K (RowEnd K V)) (x y : V) :
    x ∈ space (algebraOver k E) y ↔ x ∈ space E y := by
  rw [mem,mem]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,e⟩
    exact ⟨a,ha,e⟩
  rintro ⟨a,ha,e⟩
  exact ⟨_,⟨a,ha,rfl⟩,e⟩

variable [Algebra k C] [IsScalarTower k K C]

def actionOver (u : C →ₐ[K] RowEnd K V) : C →ₐ[k] RowEnd k V where
  toFun a := rowOver k (u a)
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply k K C,u.commutes,rowOver_scalar]

namespace Anchor

variable {J : Subgroup G} (j : J ≤ B.σ.ker)

def down : Anchor (Coefficients.constant (K := k) (G := J) (C := C)) V where
  ρ := Semi.ofLinear {
    act a := ((P.ρ.rows j a).unop.restrictScalars k)
    act_one := P.ρ.act_one
    act_mul a b := P.ρ.act_mul a b }
  post := actionOver k P.post
  pre := actionOver k P.pre
  cross a b := congrArg (rowOver k) (P.cross a b)
  move_post a b x := by
    change P.ρ.act a (P.right x b) = P.right (P.ρ.act a x) b
    rw [P.act_right,B.entrywise _ (j (J.inv_mem a.property))]
    rfl
  move_pre a b x := by
    change P.ρ.act a (P.left x b) = P.left (P.ρ.act a x) b
    rw [P.act_left,B.entrywise _ (j (J.inv_mem a.property))]
    rfl
  read := P.read.restrictScalars k
  read_post := P.read_post
  read_pre := P.read_pre
  read_act a x := by
    change P.read (P.ρ.act a x) = P.read x
    rw [P.read_act,B.entrywise _ (j (J.inv_mem a.property))]
    rfl

end Anchor

namespace Probe

variable {P} (T : Probe P) {J : Subgroup G} (j : J ≤ B.σ.ker)

def down : Probe (P.down k j) where
  E := algebraOver k T.E
  left b := ⟨_,T.left b,rfl⟩
  commute a _ hb := by
    obtain ⟨b,hb,rfl⟩ := hb
    exact congrArg (rowOver k) (T.commute a b hb)
  stable a := fun {x y} hx => (space_over k T.E _ _).mpr
    (T.stable a ((space_over k T.E x y).mp hx))

theorem algebra_down (x : V) (a : C) :
    a ∈ (T.down k j).algebra x ↔ a ∈ T.algebra x := by
  rw [mem_algebra,mem_algebra]
  exact space_over k T.E _ _

theorem test_down [Finite C] (x y : V) (a : J) (s : Cˣ) :
    (T.down k j).question.test x y a s ↔ T.question.test x y a s := by
  change space (algebraOver k T.E) (P.byRight a s x) = space (algebraOver k T.E) y ↔
    space T.E (P.byRight a s x) = space T.E y
  rw [SetLike.ext_iff,SetLike.ext_iff]
  simp only [space_over]

end Probe
end GI.Auxiliary.SingleExponential.Operators
