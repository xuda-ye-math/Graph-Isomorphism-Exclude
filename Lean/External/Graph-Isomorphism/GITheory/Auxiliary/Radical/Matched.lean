module

public import GITheory.Auxiliary.Radical.Layer

@[expose] public section

/-!
# Coefficients that agree to the current depth

The second coordinate records the inverse of the original multiplier.
The two projections onto the semisimple quotient agree on this ring.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

def matched : Subalgebra F (M × M) where
  carrier := {x | x.1 ∈ L.first ∧ x.2 ∈ L.second ∧ L.before x.1 = L.before x.2}
  zero_mem' := ⟨L.first.zero_mem,L.second.zero_mem,rfl⟩
  one_mem' := ⟨L.first.one_mem,L.second.one_mem,rfl⟩
  add_mem' {x y} hx hy := ⟨L.first.add_mem hx.1 hy.1,L.second.add_mem hx.2.1 hy.2.1,
    by rw [Prod.fst_add,Prod.snd_add,map_add,map_add,hx.2.2,hy.2.2]⟩
  mul_mem' {x y} hx hy := ⟨L.first.mul_mem hx.1 hy.1,L.second.mul_mem hx.2.1 hy.2.1,
    by rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,hx.2.2,hy.2.2]⟩
  algebraMap_mem' c := ⟨L.first.algebraMap_mem c,L.second.algebraMap_mem c,rfl⟩

theorem matched_iff {x : M × M} :
    x ∈ L.matched ↔ x.1 ∈ L.first ∧ x.2 ∈ L.second ∧ L.before x.1 = L.before x.2 := Iff.rfl

def proj : L.matched →ₐ[F] W M :=
  (bar F).comp ((AlgHom.fst F M M).comp L.matched.val)

theorem proj_fst (r : L.matched) : L.proj r = bar F r.val.1 := rfl

theorem proj_snd (r : L.matched) : L.proj r = bar F r.val.2 :=
  L.project (L.matched_iff.mp r.property).2.2

abbrev base := L.proj.range

abbrev read := L.proj.rangeRestrict

theorem onto : Function.Surjective L.read := by
  rintro ⟨_,r,rfl⟩
  exact ⟨r,rfl⟩

abbrev thin := L.proj.toLinearMap.ker

theorem thin_iff (r : L.matched) :
    r ∈ L.thin ↔ r.val.1 ∈ Ring.jacobson M ∧ r.val.2 ∈ Ring.jacobson M := by
  change L.proj r = 0 ↔ _
  rw [← bar_zero (F := F),← bar_zero (F := F),← L.proj_fst,← L.proj_snd,and_self]

def diff : L.matched →ₗ[F] L.U where
  toFun r := ⟨r.val.1-r.val.2,L.before_eq.mp (L.matched_iff.mp r.property).2.2⟩
  map_add' _ _ := Subtype.ext (add_sub_add_comm _ _ _ _)
  map_smul' c r := Subtype.ext (smul_sub c r.val.1 r.val.2).symm

def Z := L.lowerSpace ⊔ L.thin.map L.diff
abbrev V := L.U ⧸ L.Z
abbrev cls := L.Z.mkQ
def delta := L.cls.comp L.diff

theorem zero_iff (x : L.U) : L.cls x = 0 ↔ x ∈ L.Z := Submodule.Quotient.mk_eq_zero _

theorem lower_le : L.lowerSpace ≤ L.Z := le_sup_left

theorem thin_zero (r : L.matched) (hr : r ∈ L.thin) : L.delta r = 0 :=
  (L.zero_iff _).mpr ((show L.thin.map L.diff ≤ L.Z from le_sup_right) ⟨r,hr,rfl⟩)

theorem delta_eq {r t : L.matched} (h : L.read r = L.read t) : L.delta r = L.delta t := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply L.thin_zero
  change L.proj (r-t) = 0
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val h

end Layer

end GI.Auxiliary.Radical
