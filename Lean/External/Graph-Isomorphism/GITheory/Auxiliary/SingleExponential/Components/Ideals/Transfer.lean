module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Projector
public import GITheory.Auxiliary.Projection.Preserve

@[expose] public section

/-!
# Transporting one-sided ideals through algebra equivalences

Two corrections carrying the same ideal differ by a preserving
unit. Conversely a preserving unit can change a correction without
changing the ideal. The equivalence also transports the whole
preserving algebra, including singular multipliers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open Module

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

def inner (F : Type*) [Field F] [Algebra F A] (u : Aˣ) : A ≃ₐ[F] A where
  toFun x := u.val * x * (u⁻¹).val
  invFun x := (u⁻¹).val * x * u.val
  left_inv x := by simp only [mul_assoc,Units.inv_mul,Units.inv_mul_cancel_left,mul_one]
  right_inv x := by simp only [mul_assoc,Units.mul_inv,Units.mul_inv_cancel_left,mul_one]
  map_mul' x y := by simp only [mul_assoc,Units.inv_mul_cancel_left]
  map_add' x y := by simp only [mul_add,add_mul]
  commutes' c := by rw [← Algebra.commutes,mul_assoc,Units.mul_inv,mul_one]

def carry (e : B ≃ₐ[F] A) (u : Aˣ) := e.trans (inner F u)

theorem carry_apply (e : B ≃ₐ[F] A) (u : Aˣ) (x : B) :
    carry e u x = u.val * e x * (u⁻¹).val := rfl

theorem act_map (e : B ≃ₐ[F] A) (d : Hand) (x y : B) :
    e (act d x y) = act d (e x) (e y) := by cases d <;> exact map_mul _ _ _

def Maps (I : Submodule F A) (J : Submodule F B) (e : B ≃ₐ[F] A) :=
  ∀ x, x ∈ J ↔ e x ∈ I

namespace Maps

variable {I : Submodule F A} {J : Submodule F B} {e : B ≃ₐ[F] A} {d : Hand}

theorem preserve_iff (h : Maps I J e) (d : Hand) (a : B) :
    a ∈ preserve d J ↔ e a ∈ preserve d I := by
  rw [mem_preserve,mem_preserve]
  constructor
  · intro k x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← act_map]
    exact (h _).mp (k _ ((h _).mpr hx))
  · intro k x hx
    apply (h _).mpr
    rw [act_map]
    exact k _ ((h _).mp hx)

theorem projector {a : B} {b : A} (u : fixed F d a = J) (v : fixed F d b = I)
    (he : e a = b) : Maps I J e := by
  intro x
  rw [← u,← v,mem_fixed,mem_fixed,← he,← act_map,e.injective.eq_iff]

theorem via_unit {a : B} {b : A} (u : fixed F d a = J) (v : fixed F d b = I)
    {t : Aˣ} (he : t.val * e a = b * t.val) : Maps I J (carry e t) := by
  apply projector u v
  rw [carry_apply,he,mul_assoc,Units.mul_inv,mul_one]

theorem ratio (s : stable d I) {u v : Aˣ} (h : Maps I J (carry e u))
    (k : Maps I J (carry e v)) : (u * v⁻¹).val ∈ preserve d I := by
  intro x hx
  have move (y : B) :
      (u*v⁻¹).val * carry e v y = carry e u y * (u*v⁻¹).val := by
    simp only [carry_apply,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]
  cases d
  · obtain ⟨y,rfl⟩ := (carry e v).surjective x
    rw [act,move]
    exact s _ ((h _).mp ((k _).mpr hx)) _
  · obtain ⟨y,rfl⟩ := (carry e u).surjective x
    rw [act,← move]
    exact s _ ((k _).mp ((h _).mpr hx)) _

theorem change [Finite A] (s : stable d I) {u v : Aˣ} (k : Maps I J (carry e v))
    (h : (u * v⁻¹).val ∈ preserve d I) : Maps I J (carry e u) := by
  have lift {a b : Aˣ} (u : (a*b⁻¹).val ∈ preserve d I) (x : B)
      (hx : carry e b x ∈ I) : carry e a x ∈ I := by
    let w := a*b⁻¹
    have p : act d w.val (carry e b x) ∈ I := (mem_preserve d I w.val).mp u _ hx
    have e' : w.val * carry e b x * (w⁻¹).val = carry e a x := by
      simp only [w,carry_apply,mul_inv_rev,inv_inv,Units.val_mul,mul_assoc,
        Units.inv_mul_cancel_left]
    rw [← e']
    cases d
    · exact s _ p _
    · have hv := GI.Auxiliary.Projection.inverse_mem (preserve .left I) u
      have t := (mem_preserve .left I (w⁻¹).val).mp hv _ hx
      rw [mul_assoc]
      exact s _ t w.val
  intro x
  constructor
  · exact fun hx => lift h x ((k x).mp hx)
  · have a := GI.Auxiliary.Projection.inverse_mem (preserve d I) h
    rw [mul_inv_rev,inv_inv] at a
    exact fun hx => (k x).mpr (lift a x hx)

end Maps

end GI.Auxiliary.SingleExponential.Components.Ideals
