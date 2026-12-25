module

public import GITheory.Position.Batches.Cyclic

@[expose] public section

/-!
# Comparing two witnesses in the same relaxed cell

Suppose gz and z take the source batch to the same target. Quotienting
their corrected maps gives a corrected lift T of g preserving the source
span. On a cyclic generator x the two witnesses give x f T = x b.
Commutation with the complement upgrades this to f T = b, so T belongs
to the extra algebra. Any chosen lift differs by an induced coefficient.
-/

namespace GI.Position.Batches.Context

open Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {U W : Submodule F V} (R : Subalgebra F (RowEnd F U))

def entry (x : U) (W : Submodule F V) (y : V) (g : H) : Prop :=
  ∃ (u : Cˣ) (a : Rˣ), U.map (D.move g u).toLinearMap = W ∧
    D.move g u (a.val.val.unop x).val = y

theorem entry_exact (Y Y' : Subgroup H) (x : U) (hu : U = D.orbitSpan Y x.val) (y : V)
    (g : H) (hy : ∀ h ∈ Y, g⁻¹*h*g ∈ Y') (hy' : ∀ k ∈ Y', g*k*g⁻¹ ∈ Y)
    (he : ∃ u : Cˣ, D.move g u x.val = y) :
    D.entry R x (D.orbitSpan Y' y) y g := by
  obtain ⟨u,rfl⟩ := he
  exact ⟨u,1,congrArg (Submodule.map (D.move g u).toLinearMap) hu |>.trans
    (D.orbitSpan_map Y x.val u hy hy'),rfl⟩

variable {R} {x : U} {y : V} {g z : H}
  (h₁ : D.entry R x W y (g*z)) (h₂ : D.entry R x W y z)

include h₁ h₂ in
theorem relative_lift :
    ∃ u : Cˣ, ∃ hu : U.map (D.move g u).toLinearMap = U,
      ∃ a b : Rˣ, ((a.val.val * (restrictTo hu).val).unop x) = b.val.val.unop x := by
  obtain ⟨u,a,hu,hx⟩ := h₁
  obtain ⟨v,b,hv,hy⟩ := h₂
  obtain ⟨w,hw⟩ := D.move_inv z v
  obtain ⟨d,hd⟩ := D.move_mul (g*z) z⁻¹ u w
  rw [mul_inv_cancel_right, ← hw] at hd
  have he : U.map (D.move g d).toLinearMap = U := by
    rw [← hd]
    exact carry_mul hu (carry_inv hv)
  refine ⟨d,he,a,b,Subtype.ext ?_⟩
  rw [row_mul,restrict_apply, ← hd,LinearEquiv.trans_apply,hx,← hy,LinearEquiv.symm_apply_apply]

variable {M Y : Subgroup H}

include h₁ h₂ in
theorem relative_mem (hg : g ∈ M) (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M)
    (hr : R ≤ D.central Y U) :
    ∃ u : Cˣ, ∃ ht : U.map (D.move g u).toLinearMap = U, (restrictTo ht).val ∈ R := by
  obtain ⟨u,ht,a,b,he⟩ := D.relative_lift h₁ h₂
  have heq : a.val.val * (restrictTo ht).val = b.val.val :=
    D.central_ext Y U x hu ((D.central Y U).mul_mem (hr a.val.property)
      (D.restricted_central Y U hc hg ht)) (hr b.val.property) he
  refine ⟨u,ht,?_⟩
  have h := R.mul_mem (↑a⁻¹ : R).property b.val.property
  rw [← heq, ← mul_assoc,show (↑a⁻¹ : R).val * a.val.val = 1 from
    congrArg Subtype.val a.inv_mul,one_mul] at h
  exact h

include h₁ h₂ in
theorem same_cell (hg : g ∈ M) (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M)
    (hr : R ≤ D.central Y U) (ha : induced C U ≤ R) (E : D.Corrections M U) :
    ∃ h : g ∈ D.batchGroup M U, (E.lift ⟨g,h⟩).val ∈ R := by
  obtain ⟨u,ht,hm⟩ := D.relative_mem h₁ h₂ hg hu hc hr
  let l : D.batchGroup M U := ⟨g,hg,u,ht⟩
  obtain ⟨a,he⟩ := D.restrict_diff_unit ht (E.carries l)
  refine ⟨l.property,?_⟩
  change (restrictTo (E.carries l)).val ∈ R
  rw [he]
  exact R.mul_mem hm (ha a.val.property)

end GI.Position.Batches.Context
