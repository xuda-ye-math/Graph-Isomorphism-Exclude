module

public import GITheory.Auxiliary.SingleExponential.Central.Series

@[expose] public section

/-!
# Induction from an explicit coset table

Use the left action on the cosets of the chosen subgroup. A lift acts
by a block permutation matrix. Each nonzero block uses the subgroup
matrix at a word whose intermediate transversal lifts cancel exactly.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup Subgroup

variable {F G E : Type} [Field F] [Group G] [Group E]

variable (D : Extension F E G) (H : Subgroup G)

structure Transversal where
  I : Type
  [enum : Fintype I]
  [test : DecidableEq I]
  [inhabited : Nonempty I]
  act : G →* Equiv.Perm I
  t : I → E
  valid : ∀ x i, D.p ((t (act (D.p x) i))⁻¹ * x * t i) ∈ H

attribute [instance] Transversal.enum Transversal.test Transversal.inhabited

namespace Transversal

variable {D H} (P : Transversal D H) (r : Realization D H.subtype)

abbrev move := P.act.comp D.p

def step (x : E) (i : P.I) := (P.t (P.move x i))⁻¹ * x * P.t i

def key (x : E) (i : P.I) : H := ⟨D.p (P.step x i),P.valid x i⟩

def block (x : E) (i : P.I) := r.value (P.key x i) (P.step x i) rfl

theorem step_mul (x y : E) (i : P.I) :
    P.step (x*y) i = P.step x (P.move y i) * P.step y i := by
  rw [step,step,step,map_mul,Equiv.Perm.mul_apply,← mul_assoc,← mul_assoc,
    ← mul_assoc,mul_inv_cancel_right]

theorem key_mul (x y : E) (i : P.I) :
    P.key (x*y) i = P.key x (P.move y i) * P.key y i :=
  Subtype.ext ((congrArg D.p (P.step_mul x y i)).trans (map_mul _ _ _))

theorem pair_block (x : E) (i : P.I) :
    D.pair (P.step x i) (P.block r x i) = r.lift (P.key x i) :=
  r.pair_value (P.key x i) (P.step x i) rfl

theorem block_mul (x y : E) (i : P.I) :
    P.block r (x*y) i = P.block r x (P.move y i) * P.block r y i := by
  apply D.injective (P.step (x*y) i)
  rw [P.pair_block,P.key_mul,map_mul,P.step_mul,← D.pair_mul,P.pair_block,P.pair_block]

theorem step_scalar (z : D.p.ker) (i : P.I) : P.step z.val i = z.val := by
  have he : P.move z.val = 1 := by
    rw [move,MonoidHom.comp_apply,MonoidHom.mem_ker.mp z.property,map_one]
  rw [step,he,Equiv.Perm.one_apply,mem_center_iff.mp (D.central z.property),mul_assoc,
    inv_mul_cancel,mul_one]

theorem block_scalar (z : D.p.ker) (i : P.I) :
    P.block r z.val i = scalar r.I (D.χ z) := by
  have hkey : P.key z.val i = 1 :=
    Subtype.ext ((congrArg D.p (P.step_scalar z i)).trans (MonoidHom.mem_ker.mp z.property))
  apply D.injective z.val
  have e := P.pair_block r z.val i
  rw [P.step_scalar,hkey,map_one] at e
  exact e.trans (D.diagonal_one z).symm

def table (x : E) : Matrix (P.I × r.I) (P.I × r.I) F :=
  Matrix.of fun u v => if u.1 = P.move x v.1 then P.block r x v.1 u.2 v.2 else 0

theorem table_scalar (z : D.p.ker) :
    P.table r z.val = Matrix.scalar _ (D.χ z).val := by
  have he : P.move z.val = 1 := by
    rw [move,MonoidHom.comp_apply,MonoidHom.mem_ker.mp z.property,map_one]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [table,Matrix.of_apply,he,Equiv.Perm.one_apply,block_scalar,coe_scalar,
    Matrix.scalar_apply,Matrix.diagonal_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem table_mul (x y : E) : P.table r (x*y) = P.table r x * P.table r y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single (P.move y j)]
  · simp only [table,Matrix.of_apply,map_mul,Equiv.Perm.mul_apply,ite_true,block_mul,
      Units.val_mul,Matrix.mul_apply]
    split <;> simp
  · intro k _ h
    simp only [table,Matrix.of_apply,ite_eq_right h,mul_zero,Finset.sum_const_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

def induced : E →* GL (P.I × r.I) F :=
  MonoidHom.toHomUnits {
    toFun := P.table r
    map_one' := by
      have h := P.table_scalar r 1
      rwa [Subgroup.coe_one,map_one,Units.val_one,map_one] at h
    map_mul' := P.table_mul r }

theorem prescribed (z : D.p.ker) : P.induced r z.val = scalar (P.I × r.I) (D.χ z) :=
  Units.ext (P.table_scalar r z)

end Transversal

end GI.Auxiliary.SingleExponential.Central
