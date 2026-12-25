module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Idempotent
public import GIReduce.Position.Batches.Canonical
public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Computing a right identity on a left ideal

Solve the linear equation in the ideal for right multiplication to
act as its identity endomorphism. This includes the zero ideal.
A target unit transports the solution by conjugation.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

namespace IdealRows

variable {F C : Type*} [Field F] [Ring C] [Algebra F C]

abbrev space (F : Type*) [Field F] [Algebra F C] (I : Ideal C) :=
  I.restrictScalars F

def multiply (I : Ideal C) : space F I →ₗ[F] RowEnd F (space F I) where
  toFun e := op {
    toFun := fun r => ⟨r.val * e.val,I.mul_mem_left _ e.property⟩
    map_add' := fun r s => Subtype.ext (add_mul r.val s.val e.val)
    map_smul' := fun a r => Subtype.ext (smul_mul_assoc a r.val e.val) }
  map_add' e f := by
    apply unop_injective
    exact LinearMap.ext fun r => Subtype.ext (mul_add r.val e.val f.val)
  map_smul' a e := by
    apply unop_injective
    exact LinearMap.ext fun r => Subtype.ext (Algebra.mul_smul_comm a r.val e.val)

theorem eq_one (I : Ideal C) (e : space F I) :
    multiply (F := F) I e = 1 ↔ PresentsIdeal I e.val := by
  constructor
  · intro h
    refine ⟨e.property,fun r hr => ?_⟩
    exact congrArg (fun x : RowEnd F (space F I) => (x.unop ⟨r,hr⟩).val) h
  intro h
  apply unop_injective
  exact LinearMap.ext fun r => Subtype.ext (h.fixed _ r.property)

variable [DecidableEq F] {m : ℕ} (b : Basis (Fin m) F C) (I : Ideal C)

abbrev basis := (standardBasis b (space F I)).2

def generator : C :=
  (((Coordinates.fromBasis (basis b I)).solve
    (Coordinates.fromBasis (rowEndBasis (basis b I))) (multiply I) 1).getD 0).val

theorem presents [IsSemisimpleRing C] : PresentsIdeal I (generator b I) := by
  obtain ⟨e,h⟩ := PresentsIdeal.exists_of_semisimple I
  have ok : ∃ x : space F I, multiply I x = 1 :=
    ⟨⟨e,h.mem⟩,(eq_one I _).mpr h⟩
  exact (eq_one I _).mp ((Coordinates.fromBasis (basis b I)).solve_getD
    (Coordinates.fromBasis (rowEndBasis (basis b I))) (multiply I) 1 ok)

def shift (I : Ideal C) (v : Cˣ) : Ideal C where
  carrier := {r | r * (v⁻¹).val ∈ I}
  zero_mem' := by simp
  add_mem' {r s} hr hs := by
    change (r+s) * (v⁻¹).val ∈ I
    rw [add_mul]
    exact I.add_mem hr hs
  smul_mem' a r hr := by
    change a * r * (v⁻¹).val ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left a hr

theorem shifted (v : Cˣ) (r : C) : r * v.val ∈ shift I v ↔ r ∈ I := by
  change r * v.val * (v⁻¹).val ∈ I ↔ _
  rw [mul_assoc,Units.mul_inv,mul_one]

theorem conjugate {e : C} (h : PresentsIdeal I e) (v : Cˣ) :
    PresentsIdeal (shift I v) ((v⁻¹).val * e * v.val) := by
  refine ⟨(shifted _ _ _).mpr (I.mul_mem_left _ h.mem), fun r hr => ?_⟩
  rw [← mul_assoc,← mul_assoc,h.fixed _ hr,mul_assoc,Units.inv_mul,mul_one]

end IdealRows

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
