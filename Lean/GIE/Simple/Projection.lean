module

public import GIE.Simple.Coordinates

@[expose] public section

/-! # Lifting on the support of the nontrivial simple projections -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}

namespace Chart

variable [IsSimpleGroup T] [Group.IsPerfect T] (c : Chart q r T)

def Independent : Prop :=
  ∀ i j, Function.Surjective (proj c i) → Function.Surjective (proj c j) →
    ∀ f : MulAut T, (∀ x, f (proj c i x) = proj c j x) → i = j

theorem separate (normal : ∀ i, (proj c i).range.Normal) (ind : Independent c) : q.split := by
  let S := {i | Function.Surjective (proj c i)}
  have trivial (i : Fin r) (hi : i ∉ S) (x : q.overlap) : proj c i x = 1 := by
    have e := (normal i).eq_bot_or_eq_top.resolve_right
      (mt (MonoidHom.range_eq_top.mp) hi)
    have m : proj c i x ∈ (proj c i).range := ⟨x,rfl⟩
    rwa [e,Subgroup.mem_bot] at m
  apply overlap_normal
  constructor
  intro x hx y
  let z := y*x*y⁻¹
  have good : GI.Simple.OnDiagonals (proj c) S (coeff c z) := by
    intro i hi j hj f hf
    have e := ind i j hi hj f hf
    subst j
    obtain ⟨w,hw⟩ := (show Function.Surjective (proj c i) from hi) (coeff c z i)
    rw [← hw,hf]
  obtain ⟨w,hw⟩ := (GI.Simple.diagonal_iff (proj c) S (Set.toFinite S)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun _ h => h) _).mpr good
  have eq : coeff c w.val = coeff c z := by
    funext i
    by_cases h : i ∈ S
    · exact hw i h
    change proj c i w = coeff c (y*x*y⁻¹) i
    rw [trivial i h,map_mul,map_mul,map_inv,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,
      show coeff c x i = 1 from trivial i h ⟨x,hx⟩,mul_one,mul_inv_cancel]
  have e := (show q.B ≤ q.J from le_sup_right) (coeff_eq c eq)
  have m := q.J.mul_mem (show w.val.val ∈ q.J from w.property) e
  rwa [mul_inv_cancel_left] at m

end Chart

end GIE.Descent.Gap
