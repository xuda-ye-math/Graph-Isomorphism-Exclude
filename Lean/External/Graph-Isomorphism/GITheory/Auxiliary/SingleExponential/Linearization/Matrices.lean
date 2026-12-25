module

public import GITheory.Auxiliary.SingleExponential.Linearization.Forms

@[expose] public section

/-!
# Two embeddings in row order

The residue coefficient is recovered by evaluation on the copy of
one. Evaluation at a general vector defines the smaller charged
subspace. Both embeddings use the same ambient matrix algebra.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

namespace Augmented

variable (A : Augmented C U)

abbrev ambient := GI.Position.Batches.RowEnd F A.forms

abbrev rowRing {V : Type*} [AddCommGroup V] [Module F V] :
    Ring (GI.Position.Batches.RowEnd F V) := inferInstance

scoped instance ambientRing : Ring A.ambient := rowRing

theorem equal {x y : A.ambient} (h : ∀ f : A.forms, ∀ v : U,
    (x.unop f).val v = (y.unop f).val v) : x = y :=
  unop_injective (LinearMap.ext fun f => Subtype.ext (LinearMap.ext (h f)))

def pre (c : C) : End F A.forms where
  toFun f := ⟨f.val.comp (A.left c),by
    intro b x
    change f.val (A.left c (A.post b x)) = f.val (A.left c x) * b.val
    rw [A.toActions.mixed]
    exact A.form f b _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coeff : C →ₐ[F] A.ambient where
  toFun c := op (A.pre c)
  map_one' := A.equal fun f x => show f.val (A.left 1 x) = f.val x by rw [map_one]; rfl
  map_mul' a b := A.equal fun f x =>
    show f.val (A.left (a*b) x) = f.val (A.left a (A.left b x)) by rw [map_mul]; rfl
  map_zero' := A.equal fun f x => show f.val (A.left 0 x) = 0 by rw [map_zero]; exact map_zero _
  map_add' a b := A.equal fun f x =>
    show f.val (A.left (a+b) x) = f.val (A.left a x) + f.val (A.left b x) by
      rw [map_add,LinearMap.add_apply,map_add]
  commutes' a := A.equal fun f x =>
    show f.val (A.left (algebraMap F C a) x) = a • f.val x by
      rw [A.left.commutes]
      exact map_smul f.val a x

theorem coeff_apply (c : C) (f : A.forms) (v : U) :
    ((A.coeff c).unop f).val v = f.val (A.left c v) := rfl

theorem coeff_copy (c : C) (x : W) : (A.coeff c).unop (A.copy x) = A.copy (x*c.val) := by
  apply Subtype.ext
  exact LinearMap.ext fun v => by
    rw [coeff_apply,copy_apply,copy_apply,proj_left,Subalgebra.coe_mul,mul_assoc]

def read : A.ambient →ₗ[F] W where
  toFun m := (m.unop (A.copy 1)).val A.point
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_coeff (c : C) : A.read (A.coeff c) = c.val := by
  change ((A.coeff c).unop (A.copy 1)).val A.point = _
  rw [A.coeff_copy,A.read_copy,one_mul]

theorem faithful : Function.Injective A.coeff := by
  intro c d e
  exact Subtype.ext ((A.read_coeff c).symm.trans ((congrArg A.read e).trans (A.read_coeff d)))

def eval (z : U) : End F A.forms :=
  A.copy.comp ((LinearMap.applyₗ (R := F) (M₂ := W) z).comp A.forms.subtype)

def embed : U →ₗ[F] A.ambient where
  toFun z := op (A.eval z)
  map_add' x y := A.equal fun f z => by
    change (A.copy (f.val (x+y))).val z = (A.copy (f.val x) + A.copy (f.val y)).val z
    rw [map_add,map_add]
  map_smul' a x := A.equal fun f z => by
    change (A.copy (f.val (a • x))).val z = (a • A.copy (f.val x)).val z
    rw [map_smul,map_smul]

theorem embed_apply (z : U) (f : A.forms) : (A.embed z).unop f = A.copy (f.val z) := rfl

theorem injective [IsSemisimpleRing C] : Function.Injective A.embed := by
  intro x y e
  by_contra hn
  obtain ⟨f,hf⟩ := A.detect (sub_ne_zero.mpr hn)
  have v : A.copy (f.val x) = A.copy (f.val y) := LinearMap.congr_fun (congrArg unop e) f
  exact hf (by rw [map_sub,A.copy_injective v,sub_self])

theorem embed_left (c : C) (v : U) : A.coeff c * A.embed v = A.embed (A.left c v) := rfl

theorem embed_right (c : C) (v : U) : A.embed v * A.coeff c = A.embed (A.post c v) := by
  apply GI.Position.Batches.row_ext
  intro f
  rw [GI.Position.Batches.row_mul,embed_apply,coeff_copy,embed_apply,form]

theorem on_copy {v : U} (h : A.proj v = 1) (x : W) :
    (A.embed v).unop (A.copy x) = A.copy x := by
  rw [embed_apply,copy_apply,h,Subalgebra.coe_one,mul_one]

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
