module

public import GITheory.Auxiliary.SingleExponential.Central.Orientation
public import GITheory.Auxiliary.SingleExponential.Central.Signs
public import GITheory.Auxiliary.SingleExponential.Projection.Signature

@[expose] public section

/-!
# The central extension of a projective row action

Use all pairs of a label and a matrix representing it. This group need
never be listed. Its kernel consists of scalar matrices, and killing the
elements of square one therefore identifies exactly the two signs.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Matrices

open Module GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (ρ : ProjectiveRight F G V) (one : ∀ x, ρ.act 1 x = x)

def group : Subgroup (G × (RowEnd F V)ˣ) where
  carrier := {z | Model.Matches ρ z.1 z.2}
  one_mem' := ⟨1,fun x => by
    change x = (↑(1 : Fˣ) : F) • ρ.act 1 x
    rw [one,Units.val_one,one_smul]⟩
  mul_mem' := fun h k => Model.Matches.mul h k
  inv_mem' := fun h => Model.Matches.inv one h

abbrev label := (MonoidHom.fst G _).comp (group ρ one).subtype
abbrev matrix := (MonoidHom.snd _ _).comp (group ρ one).subtype

def lift (g : G) : group ρ one :=
  ⟨(g,rowUnit (ρ.act g)),1,fun x => by rw [Units.val_one,one_smul]; rfl⟩

theorem onto : Function.Surjective (label ρ one) := fun g => ⟨lift ρ one g,rfl⟩

theorem scalar {x : group ρ one} (hx : label ρ one x = 1) :
    ∃ c : Fˣ, ∀ v, push v (matrix ρ one x) = c.val • v := by
  obtain ⟨c,hc⟩ : Model.Matches ρ (label ρ one x) (matrix ρ one x) := x.property
  exact ⟨c,fun v => by rw [hc,hx,one]⟩

theorem central : (label ρ one).ker ≤ Subgroup.center (group ρ one) := by
  intro x hx
  obtain ⟨c,hc⟩ := scalar ρ one (MonoidHom.mem_ker.mp hx)
  apply Subgroup.mem_center_iff.mpr
  intro y
  refine Subtype.ext (Prod.ext ?_ (Units.ext (row_ext fun v => ?_)))
  · change label ρ one y * label ρ one x = label ρ one x * label ρ one y
    rw [MonoidHom.mem_ker.mp hx,one_mul,mul_one]
  change push (push v (matrix ρ one y)) (matrix ρ one x) =
    push (push v (matrix ρ one x)) (matrix ρ one y)
  rw [hc,hc]
  exact (map_smul (asEquiv (matrix ρ one y)) c.val v).symm

abbrev μ := signs (label ρ one) (central ρ one)
abbrev Q := group ρ one ⧸ μ ρ one
abbrev q := QuotientGroup.mk' (μ ρ one)
abbrev down := descent (label ρ one) (central ρ one)

theorem sign_of_mem {x : group ρ one} (hx : x ∈ μ ρ one) :
    matrix ρ one x = 1 ∨ matrix ρ one x = -1 := by
  obtain ⟨c,hc⟩ := scalar ρ one hx.1
  cases subsingleton_or_nontrivial V with
  | inl h => exact .inl (Units.ext (row_ext fun _ => h.elim _ _))
  | inr h =>
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have hp : c.val ^ 2 = 1 := by
      apply smul_left_injective F hv
      dsimp only
      rw [pow_two,mul_smul,← hc,← hc,← push_mul,← map_mul,← pow_two,hx.2,map_one,
        push_one,one_smul]
    rcases sq_eq_one_iff.mp hp with e | e
    · exact .inl (Units.ext (row_ext fun y => (hc y).trans (by rw [e,one_smul]; rfl)))
    exact .inr (Units.ext (row_ext fun y => (hc y).trans (by rw [e,neg_one_smul]; rfl)))

theorem sign_of_eq {x y : group ρ one} (h : q ρ one x = q ρ one y) :
    matrix ρ one y = matrix ρ one x ∨ matrix ρ one y = -matrix ρ one x := by
  have hs := sign_of_mem ρ one (show x⁻¹*y ∈ μ ρ one from QuotientGroup.eq.mp h)
  rw [map_mul,map_inv] at hs
  rcases hs with hs | hs
  · exact .inl (inv_mul_eq_one.mp hs).symm
  right
  rw [inv_mul_eq_iff_eq_mul.mp hs]
  exact Units.ext (by rw [Units.val_mul,Units.val_neg,Units.val_one,mul_neg,mul_one,Units.val_neg])

theorem eq_of_sign {x y : group ρ one} (h : label ρ one x = label ρ one y)
    (hm : matrix ρ one y = matrix ρ one x ∨ matrix ρ one y = -matrix ρ one x) :
    q ρ one x = q ρ one y := by
  have he : label ρ one (x⁻¹*y) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
  apply QuotientGroup.eq.mpr
  refine ⟨he,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change label ρ one ((x⁻¹*y)^2) = 1
    rw [map_pow,he,one_pow]
  change matrix ρ one ((x⁻¹*y)^2) = 1
  rw [map_pow,map_mul,map_inv]
  rcases hm with hm | hm
  · rw [hm,inv_mul_cancel,one_pow]
  rw [hm]
  apply Units.ext
  rw [pow_two,Units.val_mul,Units.val_mul,Units.val_neg,mul_neg,Units.inv_mul,neg_mul_neg,
    one_mul,Units.val_one]

end GI.Auxiliary.SingleExponential.Central.Matrices
