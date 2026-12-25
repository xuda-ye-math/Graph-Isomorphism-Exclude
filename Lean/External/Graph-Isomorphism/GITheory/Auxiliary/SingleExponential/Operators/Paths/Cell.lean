module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Equalizer
public import GITheory.Auxiliary.SingleExponential.Components.Simple
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# The block-matrix cell comparison on a pair stabilizer

For a subgroup `K` fixing both endpoints of a non-uniform pair `(v, w₀)`
and an offset `h₀`, represent the simultaneous path comparison
`k * h₀ ∈ pairSolutions n v w₀ true` as a single `Fixed` comparison over
`Matrix (Option L) (Option L) B`, where `L = Arrival n v w₀` and `B` is
the endomorphism (or opposite endomorphism) algebra of the one-sided
ideal `U₀` at `v`. Both effective coefficient images are simple rings,
the charged space has dimension `|L| * finrank F (Corner v.2)`, and the
ambient dimension is `((1 + |L|) * finrank F U₀) ^ 2`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Ideals Aggregate Module MulOpposite
open GI.Position.Batches

section Monomial

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Ring B]

def monomial (σ : Equiv.Perm ι) (d : ι → B) : Matrix ι ι B :=
  fun i j => if j = σ i then d i else 0

theorem monomial_mul (σ : Equiv.Perm ι) (d : ι → B) (M : Matrix ι ι B) (i j : ι) :
    (monomial σ d * M) i j = d i * M (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [monomial]
  · intro r _ hr; simp [monomial, hr]
  · simp

theorem mul_monomial (M : Matrix ι ι B) (σ : Equiv.Perm ι) (d : ι → B) (i j : ι) :
    (M * monomial σ d) i j = M i (σ.symm j) * d (σ.symm j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
  · simp [monomial]
  · intro r _ hr
    have hne : j ≠ σ r := fun e => hr ((σ.symm_apply_eq).mpr e).symm
    simp [monomial, hne]
  · simp

theorem monomial_mul_monomial (σ τ : Equiv.Perm ι) (d e : ι → B) :
    monomial σ d * monomial τ e = monomial (σ.trans τ) (fun i => d i * e (σ i)) := by
  ext i j
  rw [monomial_mul]
  change d i * (if j = τ (σ i) then e (σ i) else 0) = if j = τ (σ i) then d i * e (σ i) else 0
  split_ifs <;> simp

omit [Fintype ι] in
theorem monomial_one : monomial (Equiv.refl ι) (fun _ : ι => (1 : B)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [monomial]
  · simp [monomial, h, Ne.symm h]

def monomialUnit (σ : Equiv.Perm ι) (d : ι → Bˣ) : (Matrix ι ι B)ˣ where
  val := monomial σ (fun i => (d i).val)
  inv := monomial σ.symm (fun j => ((d (σ.symm j))⁻¹).val)
  val_inv := by
    rw [monomial_mul_monomial]
    have h1 : σ.trans σ.symm = Equiv.refl ι := Equiv.self_trans_symm σ
    rw [h1]
    convert monomial_one (ι := ι) (B := B)
    simp
  inv_val := by
    rw [monomial_mul_monomial]
    have h1 : σ.symm.trans σ = Equiv.refl ι := Equiv.symm_trans_self σ
    rw [h1]
    convert monomial_one (ι := ι) (B := B)
    simp

theorem monomialUnit_conj_diagonal (σ : Equiv.Perm ι) (d : ι → Bˣ) (c : ι → B) :
    (monomialUnit σ d).val * Matrix.diagonal c * ((monomialUnit σ d)⁻¹).val =
      Matrix.diagonal (fun i => (d i).val * c (σ i) * ((d i)⁻¹).val) := by
  ext i j
  change ((monomial σ (fun i => (d i).val) * Matrix.diagonal c) *
    monomial σ.symm (fun j => ((d (σ.symm j))⁻¹).val)) i j = _
  rw [mul_monomial, Matrix.mul_diagonal]
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply, monomial]
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal]
  · have hne : σ j ≠ σ i := fun e => h (σ.injective e.symm)
    simp [Matrix.diagonal, h, hne]

theorem monomialUnit_factor (σ τ : Equiv.Perm ι) (d e f : ι → Bˣ) :
    (monomialUnit σ d * monomialUnit τ e * (monomialUnit (σ.trans τ) f)⁻¹).val =
      Matrix.diagonal (fun i => (d i).val * (e (σ i)).val * ((f i)⁻¹).val) := by
  change (monomial σ (fun i => (d i).val) * monomial τ (fun i => (e i).val)) *
      monomial (σ.trans τ).symm (fun j => ((f ((σ.trans τ).symm j))⁻¹).val) = _
  rw [monomial_mul_monomial, monomial_mul_monomial]
  ext i j
  change (if j = (σ.trans τ).symm ((σ.trans τ) i) then _ else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, h, Ne.symm h]

end Monomial

section BaseAction

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]

def sideSpace (P R : Family F G W) (v : Vertex P R) : Submodule F W :=
  match v with
  | ⟨.right, e⟩ => columns P e
  | ⟨.left, f⟩ => rows R f

def SideAlg (F : Type) [Field F] {G W : Type} [Group G] [Ring W] [Algebra F W]
    (P R : Family F G W) (v : Vertex P R) : Type :=
  match v.1 with
  | .right => RowEnd F (sideSpace P R v)
  | .left => End F (sideSpace P R v)

instance sideAlgRing (P R : Family F G W) (v : Vertex P R) :
    Ring (SideAlg F P R v) := by
  rcases v with ⟨_ | _, _⟩ <;> dsimp [SideAlg] <;> infer_instance

instance sideAlgAlgebra (P R : Family F G W) (v : Vertex P R) :
    Algebra F (SideAlg F P R v) := by
  rcases v with ⟨_ | _, _⟩ <;> dsimp [SideAlg] <;> infer_instance

instance sideAlgFinite [Finite W] (P R : Family F G W) (v : Vertex P R) :
    Finite (SideAlg F P R v) := by
  have hEnd (E : Submodule F W) : Finite (End F E) :=
    Finite.of_injective (fun f : End F E => (f : E → E)) DFunLike.coe_injective
  rcases v with ⟨_ | _, e⟩ <;> dsimp [SideAlg]
  · let _ := hEnd (sideSpace P R ⟨.right, e⟩)
    exact Finite.of_equiv (End F (sideSpace P R ⟨.right, e⟩)) MulOpposite.opEquiv
  · exact hEnd (sideSpace P R ⟨.left, e⟩)

theorem right_mul_mem {P : Family F G W} {e : P.Center} {x : W}
    (hx : x ∈ columns P e) (a : Corner e) : x * a.val.val ∈ columns P e :=
  right_stable P e x hx a.val.val a.val.property

theorem left_mul_mem {R : Family F G W} {f : R.Center} {x : W}
    (hx : x ∈ rows R f) (a : Corner f) : a.val.val * x ∈ rows R f :=
  left_stable R f x hx a.val.val a.val.property

def sideAct (P R : Family F G W) (v : Vertex P R) :
    Corner v.2 →ₐ[F] SideAlg F P R v := by
  rcases v with ⟨_ | _, e⟩
  · refine
      { toFun := fun a => op ((LinearMap.mulRight F a.val.val).restrict
          (p := columns P e) (q := columns P e) (fun x hx => right_mul_mem hx a))
        map_one' := row_ext fun x => Subtype.ext x.property
        map_mul' := fun a b => row_ext fun x => Subtype.ext (mul_assoc x.val a.val.val b.val.val).symm
        map_zero' := row_ext fun x => Subtype.ext (mul_zero x.val)
        map_add' := fun a b => row_ext fun x => Subtype.ext (mul_add x.val a.val.val b.val.val)
        commutes' := fun r => row_ext fun x => Subtype.ext (by
          change x.val * (algebraMap F W r * e.val.val) = r • x.val
          rw [← mul_assoc, ← Algebra.commutes, mul_assoc, x.property, Algebra.smul_def]) }
  · refine
      { toFun := fun a => (LinearMap.mulLeft F a.val.val).restrict
          (p := rows R e) (q := rows R e) (fun x hx => left_mul_mem hx a)
        map_one' := LinearMap.ext fun x => Subtype.ext x.property
        map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (mul_assoc a.val.val b.val.val x.val)
        map_zero' := LinearMap.ext fun x => Subtype.ext (zero_mul x.val)
        map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (add_mul a.val.val b.val.val x.val)
        commutes' := fun r => LinearMap.ext fun x => Subtype.ext (by
          change (algebraMap F W r * e.val.val) * x.val = r • x.val
          rw [mul_assoc, x.property, Algebra.smul_def]) }

theorem sideAct_unitMap (P R : Family F G W) (v : Vertex P R) (u : (Corner v.2)ˣ) :
    ((Units.map (sideAct P R v).toMonoidHom u).val : SideAlg F P R v) = sideAct P R v u.val := rfl

theorem sideAct_unitMap_inv (P R : Family F G W) (v : Vertex P R) (u : (Corner v.2)ˣ) :
    (((Units.map (sideAct P R v).toMonoidHom u)⁻¹).val : SideAlg F P R v) =
      sideAct P R v (u⁻¹).val := rfl

theorem sideAct_injective (P R : Family F G W) (v : Vertex P R) :
    Function.Injective (sideAct P R v) := by
  rcases v with ⟨_ | _, e⟩
  · intro a b hab
    let u : columns P e := ⟨e.val.val, congrArg Subtype.val e.property.1.eq⟩
    have h := congrArg (fun f : RowEnd F (columns P e) => (f.unop u).val) hab
    have ha : e.val.val * a.val.val = a.val.val :=
      congrArg Subtype.val ((Subsemigroup.mem_corner_iff e.property.1).mp a.property).1
    have hb : e.val.val * b.val.val = b.val.val :=
      congrArg Subtype.val ((Subsemigroup.mem_corner_iff e.property.1).mp b.property).1
    change e.val.val * a.val.val = e.val.val * b.val.val at h
    rw [ha, hb] at h
    exact Subtype.ext (Subtype.ext h)
  · intro a b hab
    let u : rows R e := ⟨e.val.val, congrArg Subtype.val e.property.1.eq⟩
    have h := congrArg (fun f : End F (rows R e) => (f u).val) hab
    have ha : a.val.val * e.val.val = a.val.val :=
      congrArg Subtype.val ((Subsemigroup.mem_corner_iff e.property.1).mp a.property).2
    have hb : b.val.val * e.val.val = b.val.val :=
      congrArg Subtype.val ((Subsemigroup.mem_corner_iff e.property.1).mp b.property).2
    change a.val.val * e.val.val = b.val.val * e.val.val at h
    rw [ha, hb] at h
    exact Subtype.ext (Subtype.ext h)

theorem sideAlg_nontrivial (P R : Family F G W) (v : Vertex P R) :
    Nontrivial (SideAlg F P R v) :=
  (sideAct_injective P R v).nontrivial

theorem finrank_sideAlg [Module.Finite F W] (P R : Family F G W) (v : Vertex P R) :
    finrank F (SideAlg F P R v) = finrank F (sideSpace P R v) ^ 2 := by
  rcases v with ⟨_ | _, e⟩
  · change finrank F (RowEnd F (columns P e)) = _
    have h := (MulOpposite.opLinearEquiv F (M := End F (columns P e))).finrank_eq
    rw [← h, Module.finrank_linearMap, pow_two]; rfl
  · change finrank F (End F (rows R e)) = _
    rw [Module.finrank_linearMap, pow_two]; rfl

variable [Finite W]

def rightUnit {P : Family F G W} {e : P.Center} {g : G}
    (hg : P.labels.act e g = e) : (RowEnd F (columns P e))ˣ :=
  let hc : e.val.val * (P.lift g).val = (P.lift g).val * e.val.val :=
    (P.fixed_iff (P.base g) e).mp hg
  let hci : e.val.val * ((P.lift g)⁻¹).val = ((P.lift g)⁻¹).val * e.val.val := by
    have h := congrArg (fun z => ((P.lift g)⁻¹).val * z * ((P.lift g)⁻¹).val) hc
    simpa only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] using h.symm
  { val := op ((LinearMap.mulRight F (P.lift g).val).restrict
      (p := columns P e) (q := columns P e) (fun _ hx => right_ideal P hx hc))
    inv := op ((LinearMap.mulRight F ((P.lift g)⁻¹).val).restrict
      (p := columns P e) (q := columns P e) (fun _ hx => right_ideal P hx hci))
    val_inv := row_ext fun x => Subtype.ext (by
      change x.val * (P.lift g).val * ((P.lift g)⁻¹).val = x.val
      rw [mul_assoc, Units.mul_inv, mul_one])
    inv_val := row_ext fun x => Subtype.ext (by
      change x.val * ((P.lift g)⁻¹).val * (P.lift g).val = x.val
      rw [mul_assoc, Units.inv_mul, mul_one]) }

def leftUnit {R : Family F G W} {f : R.Center} {g : G}
    (hg : R.labels.act f g = f) : (End F (rows R f))ˣ :=
  let hc : f.val.val * (R.lift g).val = (R.lift g).val * f.val.val :=
    (R.fixed_iff (R.base g) f).mp hg
  let hci : f.val.val * ((R.lift g)⁻¹).val = ((R.lift g)⁻¹).val * f.val.val := by
    have h := congrArg (fun z => ((R.lift g)⁻¹).val * z * ((R.lift g)⁻¹).val) hc
    simpa only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] using h.symm
  { val := (LinearMap.mulLeft F (R.lift g).val).restrict
      (p := rows R f) (q := rows R f) (fun _ hx => left_ideal R hx hc)
    inv := (LinearMap.mulLeft F ((R.lift g)⁻¹).val).restrict
      (p := rows R f) (q := rows R f) (fun _ hx => left_ideal R hx hci)
    val_inv := LinearMap.ext fun x => Subtype.ext (by
      change (R.lift g).val * (((R.lift g)⁻¹).val * x.val) = x.val
      rw [← mul_assoc, Units.mul_inv, one_mul])
    inv_val := LinearMap.ext fun x => Subtype.ext (by
      change ((R.lift g)⁻¹).val * ((R.lift g).val * x.val) = x.val
      rw [← mul_assoc, Units.inv_mul, one_mul]) }

def sideLift (P R : Family F G W) (v : Vertex P R) {g : G}
    (hg : (vertex P R v.1).labels.act v.2 g = v.2) : (SideAlg F P R v)ˣ :=
  match v, hg with
  | ⟨.right, _⟩, hg => rightUnit hg
  | ⟨.left, _⟩, hg => leftUnit hg

theorem sideLift_conj (P R : Family F G W) (v : Vertex P R) {g : G}
    (hg : (vertex P R v.1).labels.act v.2 g = v.2) (a : Corner v.2) :
    (sideLift P R v hg).val * sideAct P R v a * ((sideLift P R v hg)⁻¹).val =
      sideAct P R v ((vertex P R v.1).motion.pull hg a) := by
  rcases v with ⟨_ | _, e⟩
  · apply row_ext; intro x; apply Subtype.ext
    change x.val * (P.lift g).val * a.val.val * ((P.lift g)⁻¹).val =
      x.val * ((P.lift g).val * a.val.val * ((P.lift g)⁻¹).val)
    simp only [mul_assoc]
  · apply LinearMap.ext; intro x; apply Subtype.ext
    change (R.lift g).val * (a.val.val * (((R.lift g)⁻¹).val * x.val)) =
      ((R.lift g).val * a.val.val * ((R.lift g)⁻¹).val) * x.val
    simp only [mul_assoc]

theorem sideLift_one (P R : Family F G W) (v : Vertex P R) :
    sideLift P R v ((vertex P R v.1).labels.act_one v.2) =
      Units.map (sideAct P R v).toMonoidHom (((vertex P R v.1).motion.unit v.2)⁻¹) := by
  have hval (A : Family F G W) (e : A.Center) :
      (((A.motion.unit e)⁻¹).val).val.val = (A.lift 1).val * e.val.val := by
    let u₁ : A.coeffˣ := GI.Auxiliary.Projection.restrictUnit A.coeff (A.lift 1) A.one
    have hinv : A.adjust A.identity = u₁⁻¹ :=
      Units.ext (Subtype.ext (show (1 * (A.lift 1)⁻¹).val = ((A.lift 1)⁻¹).val by rw [one_mul]))
    have hmu : A.motion.unit e = (Units.map (project F e).toMonoidHom u₁)⁻¹ := by
      change A.localize e (A.adjust A.identity) = _
      rw [hinv, map_inv]; rfl
    rw [hmu, inv_inv]; rfl
  rcases v with ⟨_ | _, e⟩
  · apply Units.ext; apply row_ext; intro x; apply Subtype.ext
    have hc : e.val.val * (P.lift 1).val = (P.lift 1).val * e.val.val :=
      (P.fixed_iff (P.base 1) e).mp (P.labels.act_one e)
    change x.val * (P.lift 1).val = x.val * (((P.motion.unit e)⁻¹).val).val.val
    rw [hval P e, ← hc, ← mul_assoc, x.property]
  · apply Units.ext; apply LinearMap.ext; intro x; apply Subtype.ext
    change (R.lift 1).val * x.val = (((R.motion.unit e)⁻¹).val).val.val * x.val
    rw [hval R e, mul_assoc, x.property]

theorem sideLift_mul (P R : Family F G W) (v : Vertex P R) {g h : G}
    (hg : (vertex P R v.1).labels.act v.2 g = v.2)
    (hh : (vertex P R v.1).labels.act v.2 h = v.2) :
    sideLift P R v hg * sideLift P R v hh =
      Units.map (sideAct P R v).toMonoidHom ((vertex P R v.1).motion.twist hg hh) *
        sideLift P R v (Operators.chain hg hh) := by
  rcases v with ⟨_ | _, e⟩
  · apply Units.ext; apply row_ext; intro x; apply Subtype.ext
    have hc : e.val.val * (P.lift (g * h)).val = (P.lift (g * h)).val * e.val.val :=
      (P.fixed_iff (P.base (g * h)) e).mp (Operators.chain hg hh)
    have hcg : e.val.val * (P.lift g).val = (P.lift g).val * e.val.val :=
      (P.fixed_iff (P.base g) e).mp hg
    have hch : e.val.val * (P.lift h).val = (P.lift h).val * e.val.val :=
      (P.fixed_iff (P.base h) e).mp hh
    have hprod : (P.lift g * P.lift h * (P.lift (g * h))⁻¹).val * (P.lift (g * h)).val =
        (P.lift g).val * (P.lift h).val := by
      rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
    change x.val * (P.lift g).val * (P.lift h).val =
      x.val * ((P.lift g * P.lift h * (P.lift (g * h))⁻¹).val * e.val.val) * (P.lift (g * h)).val
    calc
      x.val * (P.lift g).val * (P.lift h).val
          = x.val * e.val.val * (P.lift g).val * (P.lift h).val := by rw [x.property]
      _ = x.val * ((P.lift g).val * (P.lift h).val) * e.val.val := by
            rw [mul_assoc x.val, hcg, ← mul_assoc, mul_assoc (x.val * _), hch]
            simp only [mul_assoc]
      _ = x.val * ((P.lift g * P.lift h * (P.lift (g * h))⁻¹).val * (P.lift (g * h)).val) * e.val.val := by
            rw [hprod]
      _ = x.val * ((P.lift g * P.lift h * (P.lift (g * h))⁻¹).val * e.val.val) * (P.lift (g * h)).val := by
            rw [mul_assoc x.val, mul_assoc _ (P.lift (g * h)).val, ← hc]
            simp only [mul_assoc]
  · apply Units.ext; apply LinearMap.ext; intro x; apply Subtype.ext
    have hc : e.val.val * (R.lift (g * h)).val = (R.lift (g * h)).val * e.val.val :=
      (R.fixed_iff (R.base (g * h)) e).mp (Operators.chain hg hh)
    have hprod : (R.lift g * R.lift h * (R.lift (g * h))⁻¹).val * (R.lift (g * h)).val =
        (R.lift g).val * (R.lift h).val := by
      rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
    change (R.lift g).val * ((R.lift h).val * x.val) =
      ((R.lift g * R.lift h * (R.lift (g * h))⁻¹).val * e.val.val) * ((R.lift (g * h)).val * x.val)
    calc
      (R.lift g).val * ((R.lift h).val * x.val)
          = ((R.lift g).val * (R.lift h).val) * (e.val.val * x.val) := by
            rw [x.property, mul_assoc]
      _ = ((R.lift g * R.lift h * (R.lift (g * h))⁻¹).val * (R.lift (g * h)).val) * (e.val.val * x.val) := by
            rw [hprod]
      _ = ((R.lift g * R.lift h * (R.lift (g * h))⁻¹).val * e.val.val) * ((R.lift (g * h)).val * x.val) := by
            simp only [mul_assoc]
            rw [← mul_assoc (R.lift (g * h)).val, ← hc, mul_assoc]

end BaseAction

section BlockCell

structure CellInput {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    (P R : Family F G W) (x y : W) [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] where
  full : Full P R x
  w : Witnesses P R x y
  n : ℕ
  D : (network full w).Guide
  c : (network full w).Coherent n
  v : Vertex P R
  w₀ : Vertex P R
  hne : Nonempty ((network full w).Arrival n v w₀)
  K : Subgroup G
  hK : K ≤ (network full w).pairAction.stabilizer (v, w₀)

namespace CellInput

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    (I : CellInput P R x y)

abbrev N := network I.full I.w
abbrev Opt := I.N.Arrival I.n I.v I.w₀

instance optFinite : Finite I.Opt := by
  let _ : Finite (Vertex P R) := finite_vertex P R
  infer_instance

instance optFintype : Fintype I.Opt := Fintype.ofFinite _
instance optDecEq : DecidableEq I.Opt := Classical.decEq _

abbrev Alg := Matrix (Option I.Opt) (Option I.Opt) (SideAlg F P R I.v)

instance algFinite : Finite I.Alg := by
  dsimp [Alg]
  infer_instance

theorem kv (k : I.K) : I.N.ρ.act I.v k.val = I.v := congrArg Prod.fst (I.hK k.property)
theorem kw (k : I.K) : I.N.ρ.act I.w₀ k.val = I.w₀ := congrArg Prod.snd (I.hK k.property)
theorem kv_side (k : I.K) : (vertex P R I.v.1).labels.act I.v.2 k.val = I.v.2 :=
  eq_of_heq (Sigma.mk.inj (I.kv k)).2

abbrev optPerm (k : I.K) : Equiv.Perm I.Opt :=
  Network.Arrival.bijection (I.kv k) (I.kw k)

def blockPerm (k : I.K) : Equiv.Perm (Option I.Opt) :=
  Equiv.optionCongr (I.optPerm k)

theorem blockPerm_none (k : I.K) : I.blockPerm k none = none := rfl

theorem blockPerm_symm_none (k : I.K) : (I.blockPerm k).symm none = none := rfl

theorem blockPerm_some (k : I.K) (l : I.Opt) :
    I.blockPerm k (some l) = some (I.optPerm k l) := rfl

theorem blockPerm_symm_some (k : I.K) (l : I.Opt) :
    (I.blockPerm k).symm (some l) = some ((I.optPerm k).symm l) := rfl

theorem blockPerm_mul (k₁ k₂ : I.K) :
    I.blockPerm (k₁ * k₂) = (I.blockPerm k₁).trans (I.blockPerm k₂) := by
  refine Equiv.ext fun i => ?_
  cases i with
  | none => rfl
  | some l =>
    change some (l.move (I.kv (k₁ * k₂)) (I.kw (k₁ * k₂))) =
      some ((l.move (I.kv k₁) (I.kw k₁)).move (I.kv k₂) (I.kw k₂))
    congr 1
    exact Subtype.ext (I.N.ρ.act_mul l.val k₁.val k₂.val)

theorem blockPerm_one : I.blockPerm 1 = Equiv.refl _ := by
  refine Equiv.ext fun i => ?_
  cases i with
  | none => rfl
  | some l =>
    change some (l.move (I.kv 1) (I.kw 1)) = some l
    congr 1
    exact Subtype.ext (I.N.ρ.act_one l.val)

abbrev phi (l : I.Opt) : Corner I.v.2 ≃ₐ[F] Corner I.w₀.2 := (I.D.arc l).map

def weightV (l : I.Opt) (g : G) : (Corner I.v.2)ˣ :=
  Arc.unitMap (I.phi l).symm ((I.D.arc l).cost false g)

theorem sideLift_eq (k : I.K) :
    I.N.M.pull (I.kv k) = (vertex P R I.v.1).motion.pull (I.kv_side k) := by
  rcases I with ⟨_, _, _, _, _, ⟨d, e⟩, _, _, _, _⟩; rfl

theorem sideTwist_eq (k₁ k₂ : I.K) :
    I.N.M.twist (I.kv k₁) (I.kv k₂) =
      (vertex P R I.v.1).motion.twist (I.kv_side k₁) (I.kv_side k₂) := by
  rcases I with ⟨_, _, _, _, _, ⟨d, e⟩, _, _, _, _⟩; rfl

theorem law_nat_inv (l : I.Opt) (k : I.K) (b : Corner I.w₀.2) :
    ((I.weightV l k.val)⁻¹).val *
        I.N.M.pull (I.kv k) ((I.phi (I.optPerm k l)).symm b) *
        (I.weightV l k.val).val =
      (I.phi l).symm (I.N.M.pull (I.kw k) b) := by
  apply (I.phi l).injective
  have hnat := (I.D.move I.c l (I.kv k) (I.kw k)).natural ((I.phi (I.optPerm k l)).symm b)
  dsimp only [Step.fromMotion] at hnat
  have hperm : l.move (I.kv k) (I.kw k) = I.optPerm k l := rfl
  rw [hperm, AlgEquiv.apply_symm_apply] at hnat
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  have hw1 : (I.phi l) (I.weightV l k.val).val = ((I.D.arc l).cost false k.val).val :=
    AlgEquiv.apply_symm_apply _ _
  have hw2 : (I.phi l) ((I.weightV l k.val)⁻¹).val = (((I.D.arc l).cost false k.val)⁻¹).val := by
    change (I.phi l) ((I.phi l).symm (((I.D.arc l).cost false k.val)⁻¹).val) = _
    exact AlgEquiv.apply_symm_apply _ _
  rw [hw1, hw2, mul_assoc, hnat, ← mul_assoc, Units.inv_mul, one_mul]

def diagP (lam : F) (b : Corner I.w₀.2) : I.Alg :=
  Matrix.diagonal fun i =>
    match i with
    | none => algebraMap F (SideAlg F P R I.v) lam
    | some l => sideAct P R I.v ((I.phi l).symm b)

def diagR (a : Corner I.v.2) (mu : F) : I.Alg :=
  Matrix.diagonal fun i =>
    match i with
    | none => sideAct P R I.v a
    | some _ => algebraMap F (SideAlg F P R I.v) mu

def pCoeff : Subalgebra F I.Alg where
  carrier := {M | ∃ lam b, M = I.diagP lam b}
  mul_mem' := by
    rintro _ _ ⟨l1, b1, rfl⟩ ⟨l2, b2, rfl⟩
    refine ⟨l1 * l2, b1 * b2, ?_⟩
    rw [diagP, diagP, diagP, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; cases i <;> simp [map_mul]
  one_mem' := ⟨1, 1, by
    ext i j; cases i <;> cases j <;> simp [diagP, Matrix.diagonal, Matrix.one_apply]⟩
  add_mem' := by
    rintro _ _ ⟨l1, b1, rfl⟩ ⟨l2, b2, rfl⟩
    refine ⟨l1 + l2, b1 + b2, ?_⟩
    ext i j; cases i <;> cases j <;> simp only [Matrix.add_apply, diagP, Matrix.diagonal,
      Matrix.of_apply] <;> split_ifs <;> simp [map_add]
  zero_mem' := ⟨0, 0, by ext i j; cases i <;> cases j <;> simp [diagP, Matrix.diagonal]⟩
  algebraMap_mem' r := ⟨r, algebraMap F (Corner I.w₀.2) r, by
    ext i j
    cases i <;> cases j <;> simp [diagP, Matrix.diagonal, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]⟩

def rCoeff : Subalgebra F I.Alg where
  carrier := {M | ∃ a mu, M = I.diagR a mu}
  mul_mem' := by
    rintro _ _ ⟨a1, m1, rfl⟩ ⟨a2, m2, rfl⟩
    refine ⟨a1 * a2, m1 * m2, ?_⟩
    rw [diagR, diagR, diagR, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; cases i <;> simp [map_mul]
  one_mem' := ⟨1, 1, by
    ext i j; cases i <;> cases j <;> simp [diagR, Matrix.diagonal, Matrix.one_apply]⟩
  add_mem' := by
    rintro _ _ ⟨a1, m1, rfl⟩ ⟨a2, m2, rfl⟩
    refine ⟨a1 + a2, m1 + m2, ?_⟩
    ext i j; cases i <;> cases j <;> simp only [Matrix.add_apply, diagR, Matrix.diagonal,
      Matrix.of_apply] <;> split_ifs <;> simp [map_add]
  zero_mem' := ⟨0, 0, by ext i j; cases i <;> cases j <;> simp [diagR, Matrix.diagonal]⟩
  algebraMap_mem' r := ⟨algebraMap F (Corner I.v.2) r, r, by
    ext i j
    cases i <;> cases j <;> simp [diagR, Matrix.diagonal, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]⟩

def pEntry (k : I.K) : Option I.Opt → (SideAlg F P R I.v)ˣ
  | none => 1
  | some l => Units.map (sideAct P R I.v).toMonoidHom (I.weightV l k.val)⁻¹ *
      sideLift P R I.v (I.kv_side k)

def liftP (k : I.K) : I.Algˣ := monomialUnit (I.blockPerm k) (I.pEntry k)

def rEntry (k : I.K) : Option I.Opt → (SideAlg F P R I.v)ˣ
  | none => sideLift P R I.v (I.kv_side k)
  | some _ => 1

def liftR (k : I.K) : I.Algˣ := monomialUnit (Equiv.refl _) (I.rEntry k)

theorem liftP_conj_diagP (k : I.K) (lam : F) (b : Corner I.w₀.2) :
    (I.liftP k).val * I.diagP lam b * ((I.liftP k)⁻¹).val =
      I.diagP lam (I.N.M.pull (I.kw k) b) := by
  rw [liftP, diagP, monomialUnit_conj_diagonal, diagP]
  congr 1; funext i
  cases i with
  | none => simp [pEntry, blockPerm_none]
  | some l =>
    rw [blockPerm_some]
    simp only [pEntry, Units.val_mul, mul_inv_rev, sideAct_unitMap, sideAct_unitMap_inv, inv_inv]
    have hc := sideLift_conj P R I.v (I.kv_side k) ((I.phi (I.optPerm k l)).symm b)
    rw [← I.sideLift_eq k] at hc
    calc
      sideAct P R I.v ((I.weightV l k.val)⁻¹).val * (sideLift P R I.v (I.kv_side k)).val *
          sideAct P R I.v ((I.phi (I.optPerm k l)).symm b) *
          (((sideLift P R I.v (I.kv_side k))⁻¹).val * sideAct P R I.v (I.weightV l k.val).val)
          = sideAct P R I.v ((I.weightV l k.val)⁻¹).val *
            ((sideLift P R I.v (I.kv_side k)).val *
              sideAct P R I.v ((I.phi (I.optPerm k l)).symm b) *
              ((sideLift P R I.v (I.kv_side k))⁻¹).val) *
            sideAct P R I.v (I.weightV l k.val).val := by simp only [mul_assoc]
      _ = sideAct P R I.v (((I.weightV l k.val)⁻¹).val *
            I.N.M.pull (I.kv k) ((I.phi (I.optPerm k l)).symm b) *
            (I.weightV l k.val).val) := by rw [hc, ← map_mul, ← map_mul]
      _ = sideAct P R I.v ((I.phi l).symm (I.N.M.pull (I.kw k) b)) := by rw [I.law_nat_inv]

def familyP : Family F I.K I.Alg where
  coeff := I.pCoeff
  lift := I.liftP
  normal k := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨lam, b, rfl⟩
      exact ⟨lam, I.N.M.pull (I.kw k) b, I.liftP_conj_diagP k lam b⟩
    · rintro _ ⟨lam, b, rfl⟩
      let b' := (I.N.M.pull (I.kw k)).symm b
      have heq : (I.liftP k).val * I.diagP lam b' * ((I.liftP k)⁻¹).val = I.diagP lam b := by
        rw [I.liftP_conj_diagP, AlgEquiv.apply_symm_apply]
      have hback : ((I.liftP k)⁻¹).val * I.diagP lam b * (I.liftP k).val = I.diagP lam b' := by
        rw [← heq]; simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
      exact ⟨lam, b', hback⟩
  one := by
    refine ⟨1, ((I.N.M.unit I.w₀)⁻¹).val, ?_⟩
    change monomial (I.blockPerm 1) (fun i => (I.pEntry 1 i).val) = I.diagP 1 _
    rw [I.blockPerm_one]
    ext i j
    cases i with
    | none => cases j <;> simp [monomial, pEntry, diagP, Matrix.diagonal]
    | some l =>
      cases j with
      | none => simp [monomial, diagP, Matrix.diagonal]
      | some l' =>
        by_cases h : l = l'
        · subst h
          simp only [monomial, Equiv.refl_apply, ↓reduceIte, diagP, Matrix.diagonal, Matrix.of_apply]
          simp only [pEntry, Units.val_mul, sideAct_unitMap]
          have h1 := congrArg Units.val (sideLift_one P R I.v)
          have hkv1 : I.kv_side 1 = (vertex P R I.v.1).labels.act_one I.v.2 := rfl
          rw [hkv1, h1, sideAct_unitMap, ← map_mul]
          congr 1
          apply (I.phi l).injective
          rw [map_mul, AlgEquiv.apply_symm_apply]
          have hinv := congrArg (fun u : (Corner I.w₀.2)ˣ => (u⁻¹).val) (I.D.one l)
          rw [Arc.out, mul_inv_rev, ← map_inv, Units.val_mul] at hinv
          have hmv : (vertex P R I.v.1).motion.unit I.v.2 = I.N.M.unit I.v := by
            rcases I with ⟨_, _, _, _, _, ⟨d, e⟩, _, _, _, _⟩; rfl
          rw [hmv]
          have hw : (I.phi l) ((I.weightV l 1)⁻¹).val = (((I.D.arc l).cost false 1)⁻¹).val := by
            change (I.phi l) ((I.phi l).symm (((I.D.arc l).cost false 1)⁻¹).val) = _
            exact AlgEquiv.apply_symm_apply _ _
          rw [OneMemClass.coe_one, hw]; exact hinv
        · simp [monomial, diagP, Matrix.diagonal, h, Ne.symm h]
  factor k₁ k₂ := by
    let tw := I.N.M.twist (I.kw k₁) (I.kw k₂)
    refine ⟨1, tw.val, ?_⟩
    have hbp := I.blockPerm_mul k₁ k₂
    change (monomialUnit (I.blockPerm k₁) (I.pEntry k₁) *
      monomialUnit (I.blockPerm k₂) (I.pEntry k₂) *
      (monomialUnit (I.blockPerm (k₁ * k₂)) (I.pEntry (k₁ * k₂)))⁻¹).val = _
    rw [hbp, monomialUnit_factor, diagP]
    congr 1; funext i
    cases i with
    | none => simp [pEntry, blockPerm_none]
    | some l =>
      rw [blockPerm_some]
      let l1 := I.optPerm k₁ l
      simp only [pEntry, Units.val_mul, mul_inv_rev, sideAct_unitMap, sideAct_unitMap_inv, inv_inv]
      have hconj := sideLift_conj P R I.v (I.kv_side k₁) ((I.weightV l1 k₂.val)⁻¹).val
      rw [← I.sideLift_eq k₁] at hconj
      have hpull : (sideLift P R I.v (I.kv_side k₁)).val *
          sideAct P R I.v ((I.weightV l1 k₂.val)⁻¹).val =
        sideAct P R I.v (I.N.M.pull (I.kv k₁) ((I.weightV l1 k₂.val)⁻¹).val) *
          (sideLift P R I.v (I.kv_side k₁)).val := by
        have h' := congrArg (· * (sideLift P R I.v (I.kv_side k₁)).val) hconj
        simpa only [mul_assoc, Units.inv_mul, mul_one] using h'
      have hlmul := congrArg Units.val (sideLift_mul P R I.v (I.kv_side k₁) (I.kv_side k₂))
      rw [← I.sideTwist_eq k₁ k₂, Units.val_mul, Units.val_mul, sideAct_unitMap] at hlmul
      have hchain : Operators.chain (I.kv_side k₁) (I.kv_side k₂) = I.kv_side (k₁ * k₂) := rfl
      rw [hchain] at hlmul
      have hstep1 :
          sideAct P R I.v ((I.weightV l k₁.val)⁻¹).val * (sideLift P R I.v (I.kv_side k₁)).val *
            (sideAct P R I.v ((I.weightV l1 k₂.val)⁻¹).val * (sideLift P R I.v (I.kv_side k₂)).val) *
            (((sideLift P R I.v (I.kv_side (k₁ * k₂)))⁻¹).val *
              sideAct P R I.v (I.weightV l (k₁ * k₂).val).val) =
          sideAct P R I.v (((I.weightV l k₁.val)⁻¹).val *
            I.N.M.pull (I.kv k₁) ((I.weightV l1 k₂.val)⁻¹).val *
            (I.N.M.twist (I.kv k₁) (I.kv k₂)).val *
            (I.weightV l (k₁ * k₂).val).val) := by
        calc
          _ = sideAct P R I.v ((I.weightV l k₁.val)⁻¹).val *
              ((sideLift P R I.v (I.kv_side k₁)).val *
                sideAct P R I.v ((I.weightV l1 k₂.val)⁻¹).val) *
              ((sideLift P R I.v (I.kv_side k₂)).val *
                ((sideLift P R I.v (I.kv_side (k₁ * k₂)))⁻¹).val) *
              sideAct P R I.v (I.weightV l (k₁ * k₂).val).val := by simp only [mul_assoc]
          _ = sideAct P R I.v ((I.weightV l k₁.val)⁻¹).val *
              sideAct P R I.v (I.N.M.pull (I.kv k₁) ((I.weightV l1 k₂.val)⁻¹).val) *
              (((sideLift P R I.v (I.kv_side k₁)).val * (sideLift P R I.v (I.kv_side k₂)).val) *
                ((sideLift P R I.v (I.kv_side (k₁ * k₂)))⁻¹).val) *
              sideAct P R I.v (I.weightV l (k₁ * k₂).val).val := by
                rw [hpull]; simp only [mul_assoc]
          _ = sideAct P R I.v ((I.weightV l k₁.val)⁻¹).val *
              sideAct P R I.v (I.N.M.pull (I.kv k₁) ((I.weightV l1 k₂.val)⁻¹).val) *
              sideAct P R I.v (I.N.M.twist (I.kv k₁) (I.kv k₂)).val *
              sideAct P R I.v (I.weightV l (k₁ * k₂).val).val := by
                rw [hlmul]
                simp only [mul_assoc, Units.mul_inv, mul_one]
          _ = _ := by simp only [map_mul]
      rw [hstep1]
      congr 1
      apply (I.phi l).injective
      rw [AlgEquiv.apply_symm_apply, map_mul, map_mul, map_mul]
      have hnat := congrArg (I.phi l) (I.law_nat_inv l k₁ (((I.D.arc l1).cost false k₂.val)⁻¹).val)
      rw [AlgEquiv.apply_symm_apply] at hnat
      have hwt := congrArg Units.val ((I.D.move I.c l (I.kv k₁) (I.kw k₁)).weight false k₂.val)
      dsimp only [Step.fromMotion] at hwt
      have htw_eq : ∀ {j j' : Vertex P R} {g₁ g₂ : G} (p : I.N.ρ.act j g₁ = j)
          (q1 : I.N.ρ.act j g₂ = j') (q2 : I.N.ρ.act j g₂ = j),
          I.N.M.twist p q1 = I.N.M.twist p q2 := by
        intro j j' g₁ g₂ p q1 q2
        have hjj : j' = j := q1.symm.trans q2
        subst hjj; rfl
      rw [htw_eq (I.kv k₁) (show I.N.ρ.act I.v k₂.val = _ from rfl) (I.kv k₂),
        htw_eq (I.kw k₁) (show I.N.ρ.act I.w₀ k₂.val = _ from rfl) (I.kw k₂)] at hwt
      have hw1 : (I.phi l) ((I.weightV l k₁.val)⁻¹).val = (((I.D.arc l).cost false k₁.val)⁻¹).val := by
        change (I.phi l) ((I.phi l).symm (((I.D.arc l).cost false k₁.val)⁻¹).val) = _
        exact AlgEquiv.apply_symm_apply _ _
      have hw12 : (I.phi l) (I.weightV l (k₁ * k₂).val).val =
          ((I.D.arc l).cost false (k₁.val * k₂.val)).val := AlgEquiv.apply_symm_apply _ _
      have hw2 : ((I.weightV l1 k₂.val)⁻¹).val =
          (I.phi ((I.optPerm k₁) l)).symm (((I.D.arc l1).cost false k₂.val)⁻¹).val := by
        rw [weightV, ← map_inv]; rfl
      have hnat' : (((I.D.arc l).cost false k₁.val)⁻¹).val *
          (I.phi l) (I.N.M.pull (I.kv k₁) ((I.weightV l1 k₂.val)⁻¹).val) *
          ((I.D.arc l).cost false k₁.val).val =
        I.N.M.pull (I.kw k₁) (((I.D.arc l1).cost false k₂.val)⁻¹).val := by
        simpa only [map_mul, hw1, ← hw2,
          show (I.phi l) (I.weightV l k₁.val).val = ((I.D.arc l).cost false k₁.val).val from
            AlgEquiv.apply_symm_apply _ _] using hnat
      have hwt' : (I.phi l) (I.N.M.twist (I.kv k₁) (I.kv k₂)).val *
          ((I.D.arc l).cost false (k₁.val * k₂.val)).val =
        ((I.D.arc l).cost false k₁.val).val *
          I.N.M.pull (I.kw k₁) ((I.D.arc l1).cost false k₂.val).val * tw.val := by
        simp only [Units.val_mul, Arc.unitMap, Units.coe_map] at hwt
        exact hwt
      calc
        _ = ((((I.D.arc l).cost false k₁.val)⁻¹).val *
              (I.phi l) (I.N.M.pull (I.kv k₁) ((I.weightV l1 k₂.val)⁻¹).val) *
              ((I.D.arc l).cost false k₁.val).val) *
            I.N.M.pull (I.kw k₁) ((I.D.arc l1).cost false k₂.val).val * tw.val := by
              rw [hw1, hw12, mul_assoc (_ * _), hwt']; simp only [mul_assoc]
        _ = I.N.M.pull (I.kw k₁) (((I.D.arc l1).cost false k₂.val)⁻¹).val *
            I.N.M.pull (I.kw k₁) ((I.D.arc l1).cost false k₂.val).val * tw.val := by rw [hnat']
        _ = tw.val := by rw [← map_mul, Units.inv_mul, map_one, one_mul]

theorem liftR_conj_diagR (k : I.K) (a : Corner I.v.2) (mu : F) :
    (I.liftR k).val * I.diagR a mu * ((I.liftR k)⁻¹).val =
      I.diagR ((vertex P R I.v.1).motion.pull (I.kv_side k) a) mu := by
  rw [liftR, diagR, monomialUnit_conj_diagonal, diagR]
  congr 1; funext i
  cases i with
  | none => exact sideLift_conj P R I.v (I.kv_side k) a
  | some _ => simp [rEntry]

def familyR : Family F I.K I.Alg where
  coeff := I.rCoeff
  lift := I.liftR
  normal k := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, mu, rfl⟩
      exact ⟨(vertex P R I.v.1).motion.pull (I.kv_side k) a, mu, I.liftR_conj_diagR k a mu⟩
    · rintro _ ⟨a, mu, rfl⟩
      let a' := ((vertex P R I.v.1).motion.pull (I.kv_side k)).symm a
      have heq : (I.liftR k).val * I.diagR a' mu * ((I.liftR k)⁻¹).val = I.diagR a mu := by
        rw [I.liftR_conj_diagR, AlgEquiv.apply_symm_apply]
      have hback : ((I.liftR k)⁻¹).val * I.diagR a mu * (I.liftR k).val = I.diagR a' mu := by
        rw [← heq]; simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
      exact ⟨a', mu, hback⟩
  one := by
    refine ⟨(((vertex P R I.v.1).motion.unit I.v.2)⁻¹).val, 1, ?_⟩
    ext i j
    cases i with
    | none =>
      cases j with
      | none =>
        change (sideLift P R I.v (I.kv_side 1)).val =
          sideAct P R I.v (((vertex P R I.v.1).motion.unit I.v.2)⁻¹).val
        have hkv1 : I.kv_side 1 = (vertex P R I.v.1).labels.act_one I.v.2 := rfl
        rw [hkv1]
        exact congrArg Units.val (sideLift_one P R I.v)
      | some _ => simp [liftR, monomialUnit, monomial, diagR, Matrix.diagonal]
    | some l =>
      cases j with
      | none => simp [liftR, monomialUnit, monomial, diagR, Matrix.diagonal]
      | some l' =>
        by_cases h : l = l'
        · subst h; simp [liftR, monomialUnit, monomial, rEntry, diagR, Matrix.diagonal]
        · simp [liftR, monomialUnit, monomial, diagR, Matrix.diagonal, h, Ne.symm h]
  factor k₁ k₂ := by
    refine ⟨((vertex P R I.v.1).motion.twist (I.kv_side k₁) (I.kv_side k₂)).val, 1, ?_⟩
    change (monomialUnit (Equiv.refl _) (I.rEntry k₁) * monomialUnit (Equiv.refl _) (I.rEntry k₂) *
      (monomialUnit ((Equiv.refl _).trans (Equiv.refl _)) (I.rEntry (k₁ * k₂)))⁻¹).val = _
    rw [monomialUnit_factor, diagR]
    congr 1; funext i
    cases i with
    | none =>
      simp only [rEntry, Equiv.refl_apply]
      have hlmul := congrArg Units.val (sideLift_mul P R I.v (I.kv_side k₁) (I.kv_side k₂))
      rw [Units.val_mul, Units.val_mul, sideAct_unitMap] at hlmul
      have hchain : Operators.chain (I.kv_side k₁) (I.kv_side k₂) = I.kv_side (k₁ * k₂) := rfl
      rw [hchain] at hlmul
      have h' := congrArg (· * ((sideLift P R I.v (I.kv_side (k₁ * k₂)))⁻¹).val) hlmul
      simpa only [mul_assoc, Units.mul_inv, mul_one] using h'
    | some _ => simp [rEntry]

def spaceU : Submodule F I.Alg where
  carrier := {M | ∀ i, M i none = 0}
  add_mem' ha hb i := by simp [ha i, hb i]
  zero_mem' _ := rfl
  smul_mem' r _ ha i := by simp [ha i]

def spaceL : Submodule F I.Alg where
  carrier := {M | ∀ l j, M (some l) j = 0}
  add_mem' ha hb l j := by simp [ha l j, hb l j]
  zero_mem' _ _ := rfl
  smul_mem' r _ ha l j := by simp [ha l j]

def embedV : (I.Opt → Corner I.v.2) →ₗ[F] I.Alg where
  toFun f := Matrix.of fun i j =>
    match i, j with
    | none, some l => sideAct P R I.v (f l)
    | _, _ => 0
  map_add' f g := by
    ext i j
    rw [Matrix.add_apply]
    cases i <;> cases j <;> simp [map_add]
  map_smul' r f := by
    ext i j
    rw [RingHom.id_apply, Matrix.smul_apply]
    cases i <;> cases j <;> simp [map_smul]

theorem embedV_none_none (f : I.Opt → Corner I.v.2) : I.embedV f none none = 0 := rfl
theorem embedV_none_some (f : I.Opt → Corner I.v.2) (l : I.Opt) :
    I.embedV f none (some l) = sideAct P R I.v (f l) := rfl
theorem embedV_some (f : I.Opt → Corner I.v.2) (l : I.Opt) (j : Option I.Opt) :
    I.embedV f (some l) j = 0 := rfl

theorem embedV_injective : Function.Injective I.embedV := by
  intro f g h
  funext l
  exact sideAct_injective P R I.v (congrFun (congrFun h none) (some l))

def spaceV : Submodule F I.Alg := LinearMap.range I.embedV

def elemX : I.spaceV := ⟨I.embedV (fun _ => 1), ⟨fun _ => 1, rfl⟩⟩

def elemY (h₀ : G) : I.spaceV :=
  ⟨I.embedV (fun l => (I.phi l).symm ((I.D.arc l).cost true h₀).val),
    ⟨fun l => (I.phi l).symm ((I.D.arc l).cost true h₀).val, rfl⟩⟩

theorem fixed : Fixed I.familyP I.familyR I.spaceV I.spaceU I.spaceL := by
  have hright : ∀ M ∈ I.spaceV, ∀ A ∈ I.familyP.coeff, M * A ∈ I.spaceV := by
    rintro _ ⟨f, rfl⟩ _ ⟨lam, b, rfl⟩
    refine ⟨fun l => f l * (I.phi l).symm b, ?_⟩
    ext i j
    rw [diagP, Matrix.mul_diagonal]
    cases i with
    | none =>
      cases j with
      | none => simp [embedV_none_none]
      | some l => simp [embedV_none_some, map_mul]
    | some l => simp [embedV_some]
  have hleft : ∀ M ∈ I.spaceV, ∀ B ∈ I.familyR.coeff, B * M ∈ I.spaceV := by
    rintro _ ⟨f, rfl⟩ _ ⟨a, mu, rfl⟩
    refine ⟨fun l => a * f l, ?_⟩
    ext i j
    rw [diagR, Matrix.diagonal_mul]
    cases i with
    | none =>
      cases j with
      | none => simp [embedV_none_none]
      | some l => simp [embedV_none_some, map_mul]
    | some l => simp [embedV_some]
  have hmove : ∀ (k : I.K) (M : I.Alg), M ∈ I.spaceV →
      ((I.familyR.lift k)⁻¹).val * M * (I.familyP.lift k).val ∈ I.spaceV := by
    rintro k _ ⟨f, rfl⟩
    refine ⟨fun l' =>
      let l := (I.optPerm k).symm l'
      ((vertex P R I.v.1).motion.pull (I.kv_side k)).symm
        (f l * ((I.weightV l k.val)⁻¹).val), ?_⟩
    ext i j
    symm
    change ((monomial (Equiv.refl _) (fun s => ((I.rEntry k s)⁻¹).val) * I.embedV f) *
      monomial (I.blockPerm k) (fun s => (I.pEntry k s).val)) i j = _
    rw [mul_monomial, monomial_mul]
    cases i with
    | some l => simp [embedV_some]
    | none =>
      cases j with
      | none => simp [blockPerm_symm_none, embedV_none_none]
      | some l' =>
        rw [blockPerm_symm_some]
        simp only [Equiv.refl_apply, embedV_none_some, rEntry, pEntry, Units.val_mul, sideAct_unitMap]
        let l := (I.optPerm k).symm l'
        have hc := sideLift_conj P R I.v (I.kv_side k)
          (((vertex P R I.v.1).motion.pull (I.kv_side k)).symm
            (f l * ((I.weightV l k.val)⁻¹).val))
        rw [AlgEquiv.apply_symm_apply] at hc
        have hinv := congrArg (fun z =>
          ((sideLift P R I.v (I.kv_side k))⁻¹).val * z * (sideLift P R I.v (I.kv_side k)).val)
          hc.symm
        simpa only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left, map_mul] using hinv
  have hinv : Invariant I.familyP I.familyR I.spaceV := Invariant.of_base hright hleft hmove
  have hrightU : ∀ M ∈ I.spaceU, ∀ A ∈ I.familyP.coeff, M * A ∈ I.spaceU := by
    rintro M hM _ ⟨lam, b, rfl⟩ i
    rw [diagP, Matrix.mul_diagonal, hM i, zero_mul]
  have hleftL : ∀ M ∈ I.spaceL, ∀ B ∈ I.familyR.coeff, B * M ∈ I.spaceL := by
    rintro M hM _ ⟨a, mu, rfl⟩ l j
    rw [diagR, Matrix.diagonal_mul, hM l j, mul_zero]
  refine ⟨hinv, ?_, ?_, hrightU, hleftL, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩ i; cases i <;> rfl
  · rintro _ ⟨f, rfl⟩ l j; rfl
  · intro k p hp M hM
    obtain ⟨A, hA, rfl⟩ := (I.familyP.iff_unit k p).mp hp
    have hMA := hrightU M hM A.val hA
    intro i
    rw [Units.val_mul, ← Matrix.mul_assoc]
    change ((M * A.val) * monomial (I.blockPerm k) (fun s => (I.pEntry k s).val)) i none = 0
    rw [mul_monomial, blockPerm_symm_none, hMA i, zero_mul]
  · intro k r hr M hM
    obtain ⟨B, hB, rfl⟩ := (I.familyR.iff_unit k r).mp hr
    have hLM : (I.familyR.lift k).val * M ∈ I.spaceL := by
      intro l j
      change (monomial (Equiv.refl _) (fun s => (I.rEntry k s).val) * M) (some l) j = 0
      rw [monomial_mul]
      simp [hM l j]
    rw [Units.val_mul, Matrix.mul_assoc]
    exact hleftL _ hLM B.val hB
  · intro M hM B i
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro r _; simp [hM r]
  · intro M hM A l j
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro r _; simp [hM l r]

private theorem simple_of_surj {A B : Type*} [Ring A] [Ring B] [IsSimpleRing A] [Nontrivial B]
    (f : A →+* B) (hf : Function.Surjective f) : IsSimpleRing B := by
  have hinj : Function.Injective f := by
    let J := TwoSidedIdeal.mk' {a : A | f a = 0} (map_zero f)
      (fun {a b} ha hb => by change f (a + b) = 0; rw [map_add, ha, hb, add_zero])
      (fun {a} ha => by change f (-a) = 0; rw [map_neg, ha, neg_zero])
      (fun {a b} hb => by change f (a * b) = 0; rw [map_mul, hb, mul_zero])
      (fun {a b} ha => by change f (a * b) = 0; rw [map_mul, ha, zero_mul])
    have hmem (a : A) : a ∈ J ↔ f a = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    intro a b hab
    apply sub_eq_zero.mp
    by_contra hne
    have h1 := (hmem 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem J hne
      ((hmem _).mpr (by rw [map_sub, hab, sub_self])))
    rw [map_one] at h1
    exact one_ne_zero h1
  let e : A ≃+* B := RingEquiv.ofBijective f ⟨hinj, hf⟩
  exact isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun J hJ => by
    have h := (isSimpleRing_iff_isTwoSided_imp.mp inferInstance).2 (J.comap e.toRingHom)
      ⟨fun {a b} hb => by
        change e (a * b) ∈ J
        rw [map_mul]
        exact hJ.mul_mem_of_left (e b) hb⟩
    rcases h with hbot | htop
    · left
      apply bot_unique
      intro y hy
      obtain ⟨a, rfl⟩ := e.surjective y
      have ha : a = 0 := Ideal.mem_bot.mp (hbot ▸ (show a ∈ J.comap e.toRingHom from hy))
      rw [ha, map_zero]
      exact Ideal.zero_mem ⊥
    · right
      exact (Ideal.eq_top_iff_one J).mpr (by
        have h1 : (1 : A) ∈ J.comap e.toRingHom := htop ▸ Submodule.mem_top
        simpa only [Ideal.mem_comap, map_one] using h1)⟩

private theorem simple_rows_of_surj {F A M : Type*} [Field F] [Ring A] [IsSimpleRing A]
    [AddCommGroup M] [Module F M] (C : Subalgebra F (RowEnd F M))
    (hnt : (1 : RowEnd F M) ≠ 0) (g : A →+* RowEnd F M)
    (hmem : ∀ a, g a ∈ C) (hsurj : ∀ y ∈ C, ∃ a, g a = y) :
    simpleRows C := by
  have _ : Nontrivial C := ⟨⟨1, 0, fun e => hnt (congrArg Subtype.val e)⟩⟩
  let f : A →+* C :=
    { toFun := fun a => ⟨g a, hmem a⟩
      map_one' := Subtype.ext g.map_one
      map_mul' := fun a b => Subtype.ext (g.map_mul a b)
      map_zero' := Subtype.ext g.map_zero
      map_add' := fun a b => Subtype.ext (g.map_add a b) }
  exact simple_of_surj f fun ⟨y, hy⟩ => let ⟨a, ha⟩ := hsurj y hy; ⟨a, Subtype.ext ha⟩

theorem simpleRight : simpleRows I.fixed.rightAct.range := by
  have hsimple : ∀ u : Vertex P R, IsSimpleRing (Corner u.2) := by
    rintro ⟨_ | _, e⟩
    · exact @cornerSimple _ _ ‹IsSemisimpleRing P.coeff› e
    · exact @cornerSimple _ _ ‹IsSemisimpleRing R.coeff› e
  let _ : IsSimpleRing (Corner I.w₀.2) := hsimple I.w₀
  have hnt : (1 : RowEnd F I.spaceU) ≠ 0 := by
    intro e
    obtain ⟨l₀⟩ := I.hne
    have h := congrArg (fun f : RowEnd F I.spaceU =>
      ((f.unop ⟨I.elemX.val, I.fixed.leU I.elemX.property⟩).val none (some l₀))) e
    simp only [unop_one, unop_zero, one_apply_eq_self, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply, elemX, embedV_none_some, map_one] at h
    exact (sideAlg_nontrivial P R I.v).exists_pair_ne.elim fun a ⟨b, hab⟩ =>
      hab (by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero])
  have hdiag (lam : F) (b : Corner I.w₀.2) :
      I.fixed.rightAct ⟨I.diagP lam b, ⟨lam, b, rfl⟩⟩ =
        I.fixed.rightAct ⟨I.diagP 0 b, ⟨0, b, rfl⟩⟩ := by
    apply row_ext; intro M; apply Subtype.ext; ext i j
    rw [Fixed.rightAct_apply, Fixed.rightAct_apply]
    change (M.val * I.diagP lam b) i j = (M.val * I.diagP 0 b) i j
    rw [diagP, diagP, Matrix.mul_diagonal, Matrix.mul_diagonal]
    cases j with
    | none => simp [M.property i]
    | some l => rfl
  let g : Corner I.w₀.2 →+* RowEnd F I.spaceU :=
    { toFun := fun b => I.fixed.rightAct ⟨I.diagP 0 b, ⟨0, b, rfl⟩⟩
      map_one' := by
        rw [← hdiag 1 1]
        have h1 : (⟨I.diagP 1 1, ⟨1, 1, rfl⟩⟩ : I.familyP.coeff) = 1 := by
          apply Subtype.ext; ext i j
          cases i <;> cases j <;> simp [diagP, Matrix.diagonal, Matrix.one_apply]
        rw [h1, map_one]
      map_mul' := fun b₁ b₂ => by
        rw [← map_mul]; congr 1; apply Subtype.ext
        rw [Subalgebra.coe_mul]
        change I.diagP 0 (b₁ * b₂) = I.diagP 0 b₁ * I.diagP 0 b₂
        rw [diagP, diagP, diagP, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; cases i <;> simp [map_mul]
      map_zero' := by
        have h0 : (⟨I.diagP 0 0, ⟨0, 0, rfl⟩⟩ : I.familyP.coeff) = 0 := by
          apply Subtype.ext; ext i j
          cases i <;> cases j <;> simp [diagP, Matrix.diagonal]
        rw [h0, map_zero]
      map_add' := fun b₁ b₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext
        ext i j; cases i <;> cases j <;> simp [diagP, Matrix.diagonal, map_add];
          split_ifs <;> simp }
  exact simple_rows_of_surj I.fixed.rightAct.range hnt g
    (fun b => ⟨⟨I.diagP 0 b, ⟨0, b, rfl⟩⟩, rfl⟩)
    (by rintro y ⟨⟨M, lam, b, rfl⟩, rfl⟩; exact ⟨b, (hdiag lam b).symm⟩)

theorem simpleLeft : simpleRows I.fixed.leftAct.range := by
  have hsimple : ∀ u : Vertex P R, IsSimpleRing (Corner u.2) := by
    rintro ⟨_ | _, e⟩
    · exact @cornerSimple _ _ ‹IsSemisimpleRing P.coeff› e
    · exact @cornerSimple _ _ ‹IsSemisimpleRing R.coeff› e
  let _ : IsSimpleRing (Corner I.v.2) := hsimple I.v
  have hnt : (1 : RowEnd F I.spaceL) ≠ 0 := by
    intro e
    obtain ⟨l₀⟩ := I.hne
    have h := congrArg (fun f : RowEnd F I.spaceL =>
      ((f.unop ⟨I.elemX.val, I.fixed.leL I.elemX.property⟩).val none (some l₀))) e
    simp only [unop_one, unop_zero, one_apply_eq_self, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply, elemX, embedV_none_some, map_one] at h
    exact (sideAlg_nontrivial P R I.v).exists_pair_ne.elim fun a ⟨b, hab⟩ =>
      hab (by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero])
  have hdiag (a : Corner I.v.2) (mu : F) :
      I.fixed.leftAct (op ⟨I.diagR a mu, ⟨a, mu, rfl⟩⟩) =
        I.fixed.leftAct (op ⟨I.diagR a 0, ⟨a, 0, rfl⟩⟩) := by
    apply row_ext; intro M; apply Subtype.ext; ext i j
    rw [Fixed.leftAct_apply, Fixed.leftAct_apply]
    change (I.diagR a mu * M.val) i j = (I.diagR a 0 * M.val) i j
    rw [diagR, diagR, Matrix.diagonal_mul, Matrix.diagonal_mul]
    cases i with
    | none => rfl
    | some l => simp [M.property l j]
  let g : (Corner I.v.2)ᵐᵒᵖ →+* RowEnd F I.spaceL :=
    { toFun := fun a => I.fixed.leftAct (op ⟨I.diagR a.unop 0, ⟨a.unop, 0, rfl⟩⟩)
      map_one' := by
        simp only [unop_one]
        rw [← hdiag 1 1]
        have h1 : (⟨I.diagR 1 1, ⟨1, 1, rfl⟩⟩ : I.familyR.coeff) = 1 := by
          apply Subtype.ext; ext i j
          cases i <;> cases j <;> simp [diagR, Matrix.diagonal, Matrix.one_apply]
        rw [h1, op_one, map_one]
      map_mul' := fun a₁ a₂ => by
        rw [← map_mul, ← op_mul]; congr 2; apply Subtype.ext
        rw [Subalgebra.coe_mul]
        change I.diagR (a₁ * a₂).unop 0 = I.diagR a₂.unop 0 * I.diagR a₁.unop 0
        rw [diagR, diagR, diagR, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; cases i <;> simp [map_mul]
      map_zero' := by
        simp only [unop_zero]
        have h0 : (⟨I.diagR 0 0, ⟨0, 0, rfl⟩⟩ : I.familyR.coeff) = 0 := by
          apply Subtype.ext; ext i j
          cases i <;> cases j <;> simp [diagR, Matrix.diagonal]
        rw [h0, op_zero, map_zero]
      map_add' := fun a₁ a₂ => by
        rw [← map_add, ← op_add]; congr 2; apply Subtype.ext
        ext i j; cases i <;> cases j <;> simp [diagR, Matrix.diagonal, map_add] }
  exact simple_rows_of_surj I.fixed.leftAct.range hnt g
    (fun a => ⟨op ⟨I.diagR a.unop 0, ⟨a.unop, 0, rfl⟩⟩, rfl⟩)
    (by rintro y ⟨⟨⟨M, a₀, mu, rfl⟩⟩, rfl⟩; exact ⟨op a₀, (hdiag a₀ mu).symm⟩)

private theorem diagP_unit_iff (lam : F) (b : Corner I.w₀.2) :
    IsUnit (I.diagP lam b) ↔ IsUnit lam ∧ IsUnit b := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 := u.val_inv; have h2 := u.inv_val; rw [hu] at h1 h2
    have hlam : lam ≠ 0 := by
      intro hz
      have h0 := congrFun (congrFun h1 none) none
      rw [diagP, Matrix.diagonal_mul] at h0
      simp only [hz, map_zero, zero_mul, Matrix.one_apply_eq] at h0
      exact (sideAlg_nontrivial P R I.v).exists_pair_ne.elim fun a ⟨c, hac⟩ =>
        hac (by rw [← mul_one a, ← mul_one c, ← h0, mul_zero, mul_zero])
    obtain ⟨l₀⟩ := I.hne
    have hbinj : Function.Injective (fun x : Corner I.w₀.2 => b * x) := by
      intro x₁ x₂ hx
      dsimp only at hx
      apply (I.phi l₀).symm.injective
      apply sideAct_injective P R I.v
      have hc' : u.inv (some l₀) (some l₀) * sideAct P R I.v ((I.phi l₀).symm b) = 1 := by
        have h0 := congrFun (congrFun h2 (some l₀)) (some l₀)
        simpa [diagP, Matrix.mul_diagonal, Matrix.one_apply] using h0
      have hm : sideAct P R I.v ((I.phi l₀).symm b) * sideAct P R I.v ((I.phi l₀).symm x₁) =
          sideAct P R I.v ((I.phi l₀).symm b) * sideAct P R I.v ((I.phi l₀).symm x₂) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hx]
      have h' := congrArg (u.inv (some l₀) (some l₀) * ·) hm
      simpa only [← mul_assoc, hc', one_mul] using h'
    obtain ⟨b', hb'⟩ := (Finite.injective_iff_bijective.mp hbinj).2 1
    dsimp only at hb'
    have hb'l : b' * b = 1 := hbinj (by change b * (b' * b) = b * 1; rw [← mul_assoc, hb', one_mul, mul_one])
    exact ⟨isUnit_iff_ne_zero.mpr hlam, ⟨⟨b, b', hb', hb'l⟩, rfl⟩⟩
  · rintro ⟨⟨ul, rfl⟩, ⟨ub, rfl⟩⟩
    refine ⟨⟨I.diagP ul.val ub.val, I.diagP (ul⁻¹).val (ub⁻¹).val, ?_, ?_⟩, rfl⟩
    · rw [diagP, diagP, Matrix.diagonal_mul_diagonal]
      ext i j; cases i <;> cases j <;> simp [Matrix.diagonal, Matrix.one_apply, ← map_mul]
    · rw [diagP, diagP, Matrix.diagonal_mul_diagonal]
      ext i j; cases i <;> cases j <;> simp [Matrix.diagonal, Matrix.one_apply, ← map_mul]

private theorem diagR_unit_iff (a : Corner I.v.2) (mu : F) :
    IsUnit (I.diagR a mu) ↔ IsUnit a ∧ IsUnit mu := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 := u.val_inv; have h2 := u.inv_val; rw [hu] at h1 h2
    obtain ⟨l₀⟩ := I.hne
    have hmu : mu ≠ 0 := by
      intro hz
      have h0 := congrFun (congrFun h1 (some l₀)) (some l₀)
      rw [diagR, Matrix.diagonal_mul] at h0
      simp only [hz, map_zero, zero_mul, Matrix.one_apply_eq] at h0
      exact (sideAlg_nontrivial P R I.v).exists_pair_ne.elim fun x ⟨z, hxz⟩ =>
        hxz (by rw [← mul_one x, ← mul_one z, ← h0, mul_zero, mul_zero])
    have hainj : Function.Injective (fun x : Corner I.v.2 => a * x) := by
      intro x₁ x₂ hx
      dsimp only at hx
      apply sideAct_injective P R I.v
      have hc' : u.inv none none * sideAct P R I.v a = 1 := by
        have h0 := congrFun (congrFun h2 none) none
        simpa [diagR, Matrix.mul_diagonal, Matrix.one_apply] using h0
      have hm : sideAct P R I.v a * sideAct P R I.v x₁ = sideAct P R I.v a * sideAct P R I.v x₂ := by
        rw [← map_mul, ← map_mul, hx]
      have h' := congrArg (u.inv none none * ·) hm
      simpa only [← mul_assoc, hc', one_mul] using h'
    obtain ⟨a', ha'⟩ := (Finite.injective_iff_bijective.mp hainj).2 1
    dsimp only at ha'
    have ha'l : a' * a = 1 := hainj (by change a * (a' * a) = a * 1; rw [← mul_assoc, ha', one_mul, mul_one])
    exact ⟨⟨⟨a, a', ha', ha'l⟩, rfl⟩, isUnit_iff_ne_zero.mpr hmu⟩
  · rintro ⟨⟨ua, rfl⟩, ⟨um, rfl⟩⟩
    refine ⟨⟨I.diagR ua.val um.val, I.diagR (ua⁻¹).val (um⁻¹).val, ?_, ?_⟩, rfl⟩
    · rw [diagR, diagR, Matrix.diagonal_mul_diagonal]
      ext i j; cases i <;> cases j <;> simp [Matrix.diagonal, Matrix.one_apply, ← map_mul]
    · rw [diagR, diagR, Matrix.diagonal_mul_diagonal]
      ext i j; cases i <;> cases j <;> simp [Matrix.diagonal, Matrix.one_apply, ← map_mul]

theorem solutions_iff (h₀ : G) (k : I.K) :
    k ∈ Components.solutions I.familyP I.familyR I.elemX.val (I.elemY h₀).val ↔
      k.val * h₀ ∈ I.D.pairSolutions I.n I.v I.w₀ true := by
  have hmat (lam mu : F) (a : (Corner I.v.2)ˣ) (b : (Corner I.w₀.2)ˣ) :
      (I.elemX.val * (I.diagP lam b.val * (I.liftP k).val) =
        (I.diagR a.val mu * (I.liftR k).val) * (I.elemY h₀).val) ↔
      ∀ l : I.Opt,
        Arc.unitMap (I.phi l) a * (I.D.arc l).cost false k.val *
          I.N.M.send (I.kw k) ((I.D.arc (I.optPerm k l)).cost true h₀) = b := by
    have hentry :
        (I.elemX.val * (I.diagP lam b.val * (I.liftP k).val) =
          (I.diagR a.val mu * (I.liftR k).val) * (I.elemY h₀).val) ↔
        ∀ l' : I.Opt,
          let l := (I.optPerm k).symm l'
          sideAct P R I.v ((I.phi l).symm b.val * ((I.weightV l k.val)⁻¹).val) *
              (sideLift P R I.v (I.kv_side k)).val =
            sideAct P R I.v (a.val * I.N.M.pull (I.kv k)
                ((I.phi l').symm ((I.D.arc l').cost true h₀).val)) *
              (sideLift P R I.v (I.kv_side k)).val := by
      rw [← Matrix.mul_assoc I.elemX.val, Matrix.mul_assoc (I.diagR a.val mu)]
      have hlhs (l' : I.Opt) :
          ((I.elemX.val * I.diagP lam b.val) * (I.liftP k).val) none (some l') =
          let l := (I.optPerm k).symm l'
          sideAct P R I.v ((I.phi l).symm b.val * ((I.weightV l k.val)⁻¹).val) *
            (sideLift P R I.v (I.kv_side k)).val := by
        change ((I.elemX.val * I.diagP lam b.val) *
          monomial (I.blockPerm k) (fun s => (I.pEntry k s).val)) none (some l') = _
        rw [mul_monomial, blockPerm_symm_some, diagP, Matrix.mul_diagonal]
        simp only [elemX, embedV_none_some, pEntry, Units.val_mul, sideAct_unitMap,
          map_one, one_mul, ← mul_assoc, ← map_mul]
      have hrhs (l' : I.Opt) :
          (I.diagR a.val mu * ((I.liftR k).val * (I.elemY h₀).val)) none (some l') =
          sideAct P R I.v (a.val * I.N.M.pull (I.kv k)
              ((I.phi l').symm ((I.D.arc l').cost true h₀).val)) *
            (sideLift P R I.v (I.kv_side k)).val := by
        change (I.diagR a.val mu *
          (monomial (Equiv.refl _) (fun s => (I.rEntry k s).val) * (I.elemY h₀).val)) none (some l') = _
        rw [diagR, Matrix.diagonal_mul, monomial_mul]
        simp only [Equiv.refl_apply, elemY, embedV_none_some, rEntry]
        have hc := sideLift_conj P R I.v (I.kv_side k)
          ((I.phi l').symm ((I.D.arc l').cost true h₀).val)
        rw [← I.sideLift_eq k] at hc
        have h' := congrArg (· * (sideLift P R I.v (I.kv_side k)).val) hc
        simp only [mul_assoc, Units.inv_mul, mul_one] at h'
        rw [h', ← mul_assoc, ← map_mul]
      constructor
      · intro h l'
        have h0 := congrFun (congrFun h none) (some l')
        rwa [hlhs l', hrhs l'] at h0
      · intro h
        ext i j
        cases i with
        | some l =>
          change ((I.elemX.val * I.diagP lam b.val) *
              monomial (I.blockPerm k) (fun s => (I.pEntry k s).val)) (some l) j =
            (I.diagR a.val mu *
              (monomial (Equiv.refl _) (fun s => (I.rEntry k s).val) * (I.elemY h₀).val)) (some l) j
          rw [mul_monomial, diagP, Matrix.mul_diagonal, diagR, Matrix.diagonal_mul, monomial_mul]
          simp [elemX, elemY, embedV_some]
        | none =>
          cases j with
          | none =>
            change ((I.elemX.val * I.diagP lam b.val) *
                monomial (I.blockPerm k) (fun s => (I.pEntry k s).val)) none none =
              (I.diagR a.val mu *
                (monomial (Equiv.refl _) (fun s => (I.rEntry k s).val) * (I.elemY h₀).val)) none none
            rw [mul_monomial, blockPerm_symm_none, diagP, Matrix.mul_diagonal,
              diagR, Matrix.diagonal_mul, monomial_mul]
            simp [elemX, elemY, embedV_none_none]
          | some l' =>
            rw [hlhs l', hrhs l']
            exact h l'
    rw [hentry]
    constructor
    · intro h l
      have hl := h (I.optPerm k l)
      dsimp only at hl
      rw [(I.optPerm k).symm_apply_apply l] at hl
      have hv := sideAct_injective P R I.v ((sideLift P R I.v (I.kv_side k)).mul_left_inj.mp hl)
      have hphi := congrArg (I.phi l) hv
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at hphi
      have hw : (I.phi l) ((I.weightV l k.val)⁻¹).val = (((I.D.arc l).cost false k.val)⁻¹).val := by
        change (I.phi l) ((I.phi l).symm (((I.D.arc l).cost false k.val)⁻¹).val) = _
        exact AlgEquiv.apply_symm_apply _ _
      rw [hw] at hphi
      have hnat := (I.D.move I.c l (I.kv k) (I.kw k)).natural
        ((I.phi (I.optPerm k l)).symm ((I.D.arc (I.optPerm k l)).cost true h₀).val)
      dsimp only [Step.fromMotion] at hnat
      have hperm : l.move (I.kv k) (I.kw k) = I.optPerm k l := rfl
      rw [hperm, AlgEquiv.apply_symm_apply] at hnat
      have hmul := congrArg (· * ((I.D.arc l).cost false k.val).val) hphi
      simp only [mul_assoc, Units.inv_mul, mul_one] at hmul
      rw [hnat, ← mul_assoc] at hmul
      exact Units.ext hmul.symm
    · intro h l'
      let l := (I.optPerm k).symm l'
      have hl' : I.optPerm k l = l' := (I.optPerm k).apply_symm_apply l'
      apply congrArg (· * (sideLift P R I.v (I.kv_side k)).val)
      apply congrArg (sideAct P R I.v)
      apply (I.phi l).injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      have hw : (I.phi l) ((I.weightV l k.val)⁻¹).val = (((I.D.arc l).cost false k.val)⁻¹).val := by
        change (I.phi l) ((I.phi l).symm (((I.D.arc l).cost false k.val)⁻¹).val) = _
        exact AlgEquiv.apply_symm_apply _ _
      rw [hw]
      have hnat := (I.D.move I.c l (I.kv k) (I.kw k)).natural
        ((I.phi l').symm ((I.D.arc l').cost true h₀).val)
      dsimp only [Step.fromMotion] at hnat
      have hperm : l.move (I.kv k) (I.kw k) = l' := hl'
      rw [hperm, AlgEquiv.apply_symm_apply] at hnat
      have hnat' := congrArg (· * (((I.D.arc l).cost false k.val)⁻¹).val) hnat
      simp only [mul_assoc, Units.mul_inv, mul_one] at hnat'
      have hl := congrArg Units.val (h l)
      rw [hl'] at hl
      have h1 := congrArg (· * (((I.D.arc l).cost false k.val)⁻¹).val) hl.symm
      rw [hnat', ← mul_assoc]
      simpa only [Units.val_mul, Arc.unitMap_apply, Motion.send_val, mul_assoc] using h1
  constructor
  · rintro ⟨p, r, hp, hr, heq⟩
    obtain ⟨A, ⟨lam, b0, hAeq⟩, rfl⟩ := (I.familyP.iff_unit k p).mp hp
    obtain ⟨B, ⟨a0, mu, hBeq⟩, rfl⟩ := (I.familyR.iff_unit k r).mp hr
    obtain ⟨b, rfl⟩ := ((I.diagP_unit_iff lam b0).mp (hAeq ▸ A.isUnit)).2
    obtain ⟨a, rfl⟩ := ((I.diagR_unit_iff a0 mu).mp (hBeq ▸ B.isUnit)).1
    rw [Units.val_mul, Units.val_mul, hAeq, hBeq] at heq
    have hcond := (hmat lam mu a b).mp heq
    let pv_h : I.N.ρ.act I.v h₀ = I.N.ρ.act I.v h₀ := rfl
    let pw_h : I.N.ρ.act I.w₀ h₀ = I.N.ρ.act I.w₀ h₀ := rfl
    refine ⟨I.N.M.mul (I.kv k) pv_h a 1, I.N.M.mul (I.kw k) pw_h b 1, fun l => ?_⟩
    have ht := (I.D.move I.c l (I.kv k) (I.kw k)).times true h₀ a 1
    rw [Arc.out_one] at ht
    change (I.D.arc l).out true (k.val * h₀) (I.N.M.mul (I.kv k) pv_h a 1) =
      (Arc.unitMap (I.phi l) a * (I.D.arc l).cost false k.val *
        I.N.M.send (I.kw k) ((I.D.arc (I.optPerm k l)).cost true h₀)) *
        I.N.M.twist (I.kw k) pw_h at ht
    rw [hcond l] at ht
    simpa only [Motion.mul, map_one, mul_one] using ht
  · rintro ⟨a_tot, b_tot, hpass⟩
    let pv_h : I.N.ρ.act I.v h₀ = I.N.ρ.act I.v h₀ := rfl
    let pw_h : I.N.ρ.act I.w₀ h₀ = I.N.ρ.act I.w₀ h₀ := rfl
    let a : (Corner I.v.2)ˣ := a_tot * (I.N.M.twist (I.kv k) pv_h)⁻¹
    let b : (Corner I.w₀.2)ˣ := b_tot * (I.N.M.twist (I.kw k) pw_h)⁻¹
    have hcond : ∀ l : I.Opt,
        Arc.unitMap (I.phi l) a * (I.D.arc l).cost false k.val *
          I.N.M.send (I.kw k) ((I.D.arc (I.optPerm k l)).cost true h₀) = b := by
      intro l
      have ht := (I.D.move I.c l (I.kv k) (I.kw k)).times true h₀ a 1
      rw [Arc.out_one] at ht
      have ha_eq : (Step.fromMotion I.N.M (I.kv k)).mul h₀ a 1 = a_tot := by
        change a * Arc.unitMap _ 1 * I.N.M.twist (I.kv k) pv_h = a_tot
        simp only [a, map_one, mul_one, inv_mul_cancel_right]
      rw [ha_eq, hpass l] at ht
      change b_tot = (Arc.unitMap (I.phi l) a * (I.D.arc l).cost false k.val *
          I.N.M.send (I.kw k) ((I.D.arc (I.optPerm k l)).cost true h₀)) *
          I.N.M.twist (I.kw k) pw_h at ht
      have h' := congrArg (· * (I.N.M.twist (I.kw k) pw_h)⁻¹) ht.symm
      simpa only [b, mul_inv_cancel_right] using h'
    have heq := (hmat 1 1 a b).mpr hcond
    obtain ⟨uA, huA⟩ := (I.diagP_unit_iff 1 b.val).mpr ⟨isUnit_one, b.isUnit⟩
    obtain ⟨uB, huB⟩ := (I.diagR_unit_iff a.val 1).mpr ⟨a.isUnit, isUnit_one⟩
    refine ⟨uA * I.liftP k, uB * I.liftR k,
      I.familyP.correct ⟨1, b.val, huA⟩ k,
      I.familyR.correct ⟨a.val, 1, huB⟩ k, ?_⟩
    simpa only [Units.val_mul, huA, huB] using heq

theorem finrank_V [Module.Finite F W] :
    finrank F I.spaceV = Nat.card I.Opt * finrank F (Corner I.v.2) := by
  have heq : finrank F I.spaceV = finrank F (I.Opt → Corner I.v.2) :=
    (LinearEquiv.ofInjective I.embedV I.embedV_injective).finrank_eq.symm
  rw [heq, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

theorem finrank_Alg [Module.Finite F W] :
    finrank F I.Alg = ((1 + Nat.card I.Opt) * finrank F (sideSpace P R I.v)) ^ 2 := by
  dsimp only [Alg]
  rw [Module.finrank_matrix, finrank_sideAlg, Fintype.card_option,
    Nat.card_eq_fintype_card, add_comm]
  ring

theorem finrank_Alg_le [Module.Finite F W] {m : ℕ}
    (hm : 1 ≤ m) (hW : finrank F W ≤ m ^ 4) (hopt : Nat.card I.Opt ≤ m - 1) :
    finrank F I.Alg ≤ m ^ 10 := by
  rw [I.finrank_Alg]
  have h1 : 1 + Nat.card I.Opt ≤ m := by omega
  have h2 : finrank F (sideSpace P R I.v) ≤ m ^ 4 :=
    (Submodule.finrank_le (sideSpace P R I.v)).trans hW
  have h3 : (1 + Nat.card I.Opt) * finrank F (sideSpace P R I.v) ≤ m ^ 5 :=
    (Nat.mul_le_mul h1 h2).trans_eq (by ring)
  exact (Nat.pow_le_pow_left h3 2).trans_eq (by ring)

end CellInput

end BlockCell

end GI.Auxiliary.SingleExponential.Operators.Paths
