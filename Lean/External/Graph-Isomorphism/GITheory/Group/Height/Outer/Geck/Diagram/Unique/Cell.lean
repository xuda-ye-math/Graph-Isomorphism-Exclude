module

public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Monomial

@[expose] public section

/-!
# Uniqueness of the three factors in a split Bruhat cell

The unipotent factors of a general expression need not be unique.
Requiring the left factor to become negative under the inverse
representative removes this ambiguity by opposite disjointness.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] {u v u' v' : Rep b K}

theorem cell_monomial_unique
    (hu : u ∈ (splitDatum b K).U) (hv : v ∈ (splitDatum b K).U)
    (hu' : u' ∈ (splitDatum b K).U) (hv' : v' ∈ (splitDatum b K).U)
    (n n' : monomial b K) (he : u * n.val * v = u' * n'.val * v') : n = n' := by
  let U := (splitDatum b K).U
  refine monomial_unique (U.mul_mem (U.inv_mem hu') hu)
    (U.mul_mem hv' (U.inv_mem hv)) n n' ?_
  simpa only [mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel_left] using
    congrArg (fun z => u'⁻¹ * z * v⁻¹) he

theorem cell_unique
    (hu : u ∈ (splitDatum b K).U) (hv : v ∈ (splitDatum b K).U)
    (hu' : u' ∈ (splitDatum b K).U) (hv' : v' ∈ (splitDatum b K).U)
    (n n' : monomial b K)
    (hn : n.val⁻¹ * u * n.val ∈ (splitDatum b K).opposite)
    (hn' : n'.val⁻¹ * u' * n'.val ∈ (splitDatum b K).opposite)
    (he : u * n.val * v = u' * n'.val * v') :
    u = u' ∧ n = n' ∧ v = v' := by
  obtain rfl := cell_monomial_unique hu hv hu' hv' n n' he
  have hc : (n.val⁻¹ * u * n.val) * v = (n.val⁻¹ * u' * n.val) * v' := by
    simpa only [mul_assoc] using congrArg (n.val⁻¹ * ·) he
  have hd := Subgroup.mul_injective_of_disjoint (split_disjoint b K)
    (a₁ := (⟨_,hn⟩,⟨_,hv⟩)) (a₂ := (⟨_,hn'⟩,⟨_,hv'⟩)) hc
  obtain ⟨hl,hr⟩ := Prod.ext_iff.mp hd
  exact ⟨mul_left_cancel (mul_right_cancel (congrArg Subtype.val hl)),
    rfl,congrArg Subtype.val hr⟩

end GI.Geck.Bruhat
