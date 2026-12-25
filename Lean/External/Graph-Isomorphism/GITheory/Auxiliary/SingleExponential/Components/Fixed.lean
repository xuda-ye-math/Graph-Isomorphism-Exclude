module

public import GITheory.Auxiliary.SingleExponential.Components.System
public import GITheory.Position.Batches.Coefficients

@[expose] public section

/-!
# The charged component space and its one-sided extensions

Only simultaneous lifts need preserve the charged space. The auxiliary
right and left modules carry the individual lifts, so centralizing one
lift never requires it to act on the charged space alone.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]

open GI.Position.Batches MulOpposite

structure Invariant (P R : Family F G W) (V : Submodule F W) : Prop where
  right : ∀ x ∈ V, ∀ a ∈ P.coeff, x * a ∈ V
  left : ∀ x ∈ V, ∀ b ∈ R.coeff, b * x ∈ V
  move : ∀ (g : G) (p r : Wˣ), P.allows g p → R.allows g r →
    ∀ x ∈ V, (r⁻¹).val * x * p.val ∈ V

structure Fixed (P R : Family F G W) (V U L : Submodule F W) : Prop extends Invariant P R V where
  leU : V ≤ U
  leL : V ≤ L
  rightU : ∀ x ∈ U, ∀ a ∈ P.coeff, x * a ∈ U
  leftL : ∀ x ∈ L, ∀ b ∈ R.coeff, b * x ∈ L
  liftU : ∀ (g : G) (p : Wˣ), P.allows g p → ∀ x ∈ U, x * p.val ∈ U
  liftL : ∀ (g : G) (r : Wˣ), R.allows g r → ∀ x ∈ L, r.val * x ∈ L
  idealU : ∀ x ∈ U, ∀ b : W, b * x ∈ U
  idealL : ∀ x ∈ L, ∀ a : W, x * a ∈ L

variable {P R : Family F G W} {V U L : Submodule F W}

theorem Invariant.total (P R : Family F G W) : Invariant P R ⊤ :=
  ⟨fun _ _ _ _ => trivial,fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩

theorem Invariant.reindex (h : Invariant P R V) {H : Type*} [Group H] (f : H →* G) :
    Invariant (P.reindex f) (R.reindex f) V :=
  ⟨h.right,h.left,fun g => h.move (f g)⟩

theorem Invariant.of_base [Finite W]
    (hr : ∀ x ∈ V, ∀ a ∈ P.coeff, x * a ∈ V)
    (hl : ∀ x ∈ V, ∀ b ∈ R.coeff, b * x ∈ V)
    (hm : ∀ g, ∀ x ∈ V, ((R.lift g)⁻¹).val * x * (P.lift g).val ∈ V) :
    Invariant P R V := by
  refine ⟨hr,hl,?_⟩
  intro g p r hp ht x hx
  obtain ⟨a,ha,rfl⟩ := (P.iff_unit _ _).mp hp
  obtain ⟨b,hb,rfl⟩ := (R.iff_unit _ _).mp ht
  have t := hm g _ (hr _ (hl x hx _ (GI.Auxiliary.Projection.inverse_mem R.coeff hb)) _ ha)
  simpa only [mul_inv_rev,Units.val_mul,mul_assoc] using t

theorem Invariant.back [Finite W] (h : Invariant P R V)
    {g : G} {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r) {y : W} (hy : y ∈ V) :
    r.val * y * (p⁻¹).val ∈ V := by
  simpa only [inv_inv] using h.move _ _ _ (P.inverse hp) (R.inverse hr) _ hy

namespace Fixed

variable (h : Fixed P R V U L)

include h in
theorem reindex {H : Type*} [Group H] (f : H →* G) :
    Fixed (P.reindex f) (R.reindex f) V U L :=
  ⟨h.toInvariant.reindex f,h.leU,h.leL,h.rightU,h.leftL,
    fun g => h.liftU (f g),fun g => h.liftL (f g),h.idealU,h.idealL⟩

def rightAct : P.coeff →ₐ[F] RowEnd F U where
  toFun a := op ((LinearMap.mulRight F a.val).restrict (p := U) (q := U)
    (fun x hx => h.rightU x hx a.val a.property))
  map_one' := row_ext fun x => Subtype.ext (mul_one x.val)
  map_mul' a b := row_ext fun x => Subtype.ext (mul_assoc x.val a.val b.val).symm
  map_zero' := row_ext fun x => Subtype.ext (mul_zero x.val)
  map_add' a b := row_ext fun x => Subtype.ext (mul_add x.val a.val b.val)
  commutes' a := row_ext fun x => Subtype.ext (by
    change x.val * algebraMap F W a = a • x.val
    rw [← Algebra.commutes,Algebra.smul_def])

def leftAct : R.coeffᵐᵒᵖ →ₐ[F] RowEnd F L where
  toFun b := op ((LinearMap.mulLeft F b.unop.val).restrict (p := L) (q := L)
    (fun x hx => h.leftL x hx b.unop.val b.unop.property))
  map_one' := row_ext fun x => Subtype.ext (one_mul x.val)
  map_mul' a b := row_ext fun x => Subtype.ext (mul_assoc b.unop.val a.unop.val x.val)
  map_zero' := row_ext fun x => Subtype.ext (zero_mul x.val)
  map_add' a b := row_ext fun x => Subtype.ext (add_mul a.unop.val b.unop.val x.val)
  commutes' a := row_ext fun x => Subtype.ext (by
    change algebraMap F W a * x.val = a • x.val
    rw [Algebra.smul_def])

theorem rightAct_apply (a : P.coeff) (x : U) :
    ((h.rightAct a).unop x).val = x.val * a.val := rfl

theorem leftAct_apply (b : R.coeffᵐᵒᵖ) (x : L) :
    ((h.leftAct b).unop x).val = b.unop.val * x.val := rfl

end Fixed
end GI.Auxiliary.SingleExponential.Components
