module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Basis

@[expose] public section

/-!
# An ordered prime basis for the space of native linear maps
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.RuleBasis

open GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Common
open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F K D C : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup D] [Module K D] [Module F D] [IsScalarTower F K D]
    [Ring C] [Algebra K C] [Algebra F C] [IsScalarTower F K C]

def scalars (F K D : Type*) [Field F] [Field K] [Algebra F K]
    [AddCommGroup D] [Module K D] [Module F D] [IsScalarTower F K D] :
    K →ₗ[F] RowEnd F D where
  toFun a := op ((LinearMap.lsmul K D a).restrictScalars F)
  map_add' a b := row_ext fun x => add_smul a b x
  map_smul' t a := row_ext fun x => smul_assoc t a x

def difference (f : D →ₗ[F] C) : K →ₗ[F] (D →ₗ[F] C) where
  toFun a := f.comp (scalars F K D a).unop - (LinearMap.mulLeft F (algebraMap K C a)).comp f
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change f ((a+b) • x) - algebraMap K C (a+b) * f x = (f (a • x) - algebraMap K C a * f x) + (f (b • x) - algebraMap K C b * f x)
    rw [add_smul,map_add,map_add,add_mul]
    abel
  map_smul' t a := by
    apply LinearMap.ext
    intro x
    change f ((t • a) • x) - algebraMap K C (t • a) * f x = t • (f (a • x) - algebraMap K C a * f x)
    rw [smul_assoc,map_smul,← Algebra.smul_def,smul_assoc,Algebra.smul_def a,smul_sub]

theorem difference_apply (f : D →ₗ[F] C) (a : K) (x : D) :
    difference f a x = f (a • x) - algebraMap K C a * f x := rfl

def equations : (D →ₗ[F] C) →ₗ[F] (K →ₗ[F] (D →ₗ[F] C)) where
  toFun := difference
  map_add' f g := by
    ext a x
    simp only [difference_apply,LinearMap.add_apply,mul_add]
    abel
  map_smul' t f := by
    ext a x
    simp only [difference_apply,LinearMap.smul_apply,mul_smul_comm,smul_sub,RingHom.id_apply]

abbrev incl (F K D C : Type*) [Field F] [Field K] [Algebra F K]
    [AddCommGroup D] [Module K D] [Module F D] [IsScalarTower F K D]
    [Ring C] [Algebra K C] [Algebra F C] [IsScalarTower F K C] :
    (D →ₗ[K] C) →ₗ[F] (D →ₗ[F] C) :=
  LinearMap.restrictScalarsₗ F K D C F

theorem injective : Function.Injective (incl F K D C) := LinearMap.restrictScalars_injective F

theorem kernel : (equations (D := D) (F := F) (K := K) (C := C)).ker = (incl F K D C).range := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨{ toFun := f, map_add' := map_add f, map_smul' := ?_ },rfl⟩
    intro a x
    rw [RingHom.id_apply,Algebra.smul_def]
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun h a) x)
  rintro ⟨g,rfl⟩
  ext a x
  change g (a • x) - algebraMap K C a * g x = 0
  rw [map_smul,Algebra.smul_def,sub_self]

variable [DecidableEq F] {k n m : ℕ} (e : Basis (Fin k) F K)
    (b : Basis (Fin n) F D) (c : Basis (Fin m) F C)

abbrev maps := (b.linearMap c).reindex finProdFinEquiv
abbrev system := (e.linearMap (maps b c)).reindex finProdFinEquiv

def rows := Fiber.rows (V := D →ₗ[F] C) (W := K →ₗ[F] D →ₗ[F] C)
  (Coordinates.fromBasis (maps b c))
  (Coordinates.fromBasis (system e b c)) equations []

theorem span : rowSpan F (rows e b c) = (incl F K D C).range := by
  rw [rows,Fiber.span,show rowSpan F ([] : List (K →ₗ[F] (D →ₗ[F] C))) = ⊥ by simp [rowSpan]]
  exact kernel

def base : IndexedBasis F (incl F K D C).range :=
  explicitBasis (maps b c) _ _ (span e b c)

abbrev native : IndexedBasis F (D →ₗ[K] C) :=
  let r := base e b c
  ⟨r.1,r.2.map (LinearEquiv.ofInjective (incl F K D C) injective).symm⟩

theorem native_apply (a : Fin (native e b c).1) :
    incl F K D C ((native e b c).2 a) = (base e b c).2 a := by
  let h := LinearEquiv.ofInjective (incl F K D C) injective
  change incl F K D C (((base e b c).2.map h.symm) a) = _
  rw [Basis.map_apply]
  exact congrArg Subtype.val (h.apply_symm_apply _)

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.RuleBasis
