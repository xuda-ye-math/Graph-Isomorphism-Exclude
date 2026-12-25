module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Anisotropic
public import GITheory.Group.Height.Outer.Orthogonal.Field.Large

@[expose] public section

/-!
# Scalar transport on an anisotropic complement

In dimensions one and two the complement is anisotropic. The
conjugates of square scalars have order dividing the order of the
field's unit group and hence have scalar squares. Fourth powers
recover the entire field in the required size range.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

include hr in
omit [Finite F] in
theorem small_anisotropic (hd : Module.finrank F Z < 3) : ∀ v, R v = 0 → v = 0 := by
  have hh := hr.nontrivial
  by_cases h : Module.finrank F Z = 2
  · exact hr.two h
  intro v hv
  by_contra hn
  exact Cone.line_value hr.nondeg (by omega) hn hv

omit [Finite Z] in
theorem transported_power (A : Z ≃+ Z) (L : Z ≃ₗ[F] Z) (r : F)
    (h : ∀ v, L (A v) = A (r • v)) : ∀ y, (L ^ Nat.card F) y = L y := by
  let _ := Fintype.ofFinite F
  have hp (n : ℕ) (x : Z) : (L ^ n) (A x) = A ((r^n) • x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change L ((L ^ n) (A x)) = _
      rw [ih,h,mul_smul]
  intro y
  obtain ⟨x,rfl⟩ := A.surjective y
  rw [hp,h,Nat.card_eq_fintype_card,FiniteField.pow_card]

include hq in
theorem small_field_action (hd : Module.finrank F Z < 3) (hs : 16 < Nat.card F)
    (a : pair hr q) :
    ∃ σ : RingAut F, ∀ (c : F) (x : Z),
      coord hr q hk a (c • x) = σ c • coord hr q hk a x := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  let _ : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  apply field_of_all_scalars
  apply full_of_fourth _ hs
  intro c
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨L,⟨t,_,hm⟩,he⟩ := transport_square hr q hq hk a c hc
  have hp := transported_power _ L _ he
  have hx := anisotropic_square (small_anisotropic hr hd) L t hm hp
  refine ⟨t^2,fun x => ?_⟩
  rw [← hx,he,he,smul_smul,← pow_add]

end GI.Height.OuterBudget.Quad
