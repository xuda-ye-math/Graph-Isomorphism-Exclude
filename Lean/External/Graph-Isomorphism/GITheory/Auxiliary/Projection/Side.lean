module

public import GITheory.Auxiliary.Projection.Origin
public import GITheory.Group.Coset

@[expose] public section

/-!
# One permutation action with a commuting correcting algebra

The permutation label and its correcting unit are stored separately.
The matrix image can be nonfaithful on the product. All nonunit
coefficients remain available to generate the source algebra.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Side (F G V : Type*) [Field F] [Group G] [AddCommGroup V] [Module F V] where
  coeff : Subalgebra F (RowEnd F V)
  action : G →* (RowEnd F V)ˣ
  commute : ∀ g, ∀ a ∈ coeff, (action g).val*a = a*(action g).val

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

namespace Side

variable (A : Side F G V)

abbrev Pair := G × A.coeffˣ

def matrix : A.Pair →* (RowEnd F V)ˣ where
  toFun g := A.action g.1 * extend g.2
  map_one' := by simp [extend]
  map_mul' g h := by
    have he : A.action h.1 * extend g.2 = extend g.2 * A.action h.1 :=
      Units.ext (A.commute _ _ (extend_mem _))
    rw [Prod.fst_mul,Prod.snd_mul,map_mul,
      show extend (g.2*h.2) = extend g.2 * extend h.2 from map_mul _ _ _]
    rw [mul_assoc,← mul_assoc (A.action h.1),he,mul_assoc (extend g.2),← mul_assoc]

theorem eval (g : G) (u : A.coeffˣ) : A.matrix (g,u) = A.action g * extend u := rfl

theorem correction (u : A.coeffˣ) : A.matrix (1,u) = extend u := by
  rw [A.eval,map_one,one_mul]

def operators : Set (RowEnd F V) :=
  {a | a ∈ A.coeff ∨ ∃ t, (A.matrix t).val = a}

theorem coeff_mem {a : RowEnd F V} (ha : a ∈ A.coeff) : a ∈ A.operators := Or.inl ha

theorem mat_mem (t : A.Pair) : (A.matrix t).val ∈ A.operators := Or.inr ⟨t,rfl⟩

theorem ext_mem (u : A.coeffˣ) : (extend u).val ∈ A.operators := A.coeff_mem (extend_mem u)

theorem compatible (u : A.coeffˣ) : Keeps A.operators (extend u) := by
  rintro a (ha | ⟨t,rfl⟩)
  · exact A.coeff_mem (A.coeff.mul_mem ha (extend_mem _))
  · right
    exact ⟨t*(1,u),by rw [map_mul,A.correction,Units.val_mul]⟩

variable [Finite (RowEnd F V)]

def allowed (U : Submodule F V) : Subgroup A.Pair :=
  { carrier := {p | (A.matrix p).val ∈ preserve U}
    mul_mem' := by
      intro g h hg hh
      rw [Set.mem_ofPred_eq,map_mul,Units.val_mul]
      exact (preserve U).mul_mem hg hh
    one_mem' := by rw [Set.mem_ofPred_eq,map_one,Units.val_one]; exact (preserve U).one_mem
    inv_mem' := by
      intro g hg
      rw [Set.mem_ofPred_eq,map_inv]
      exact inverse_mem _ hg }

end Side

end GI.Auxiliary.Projection
