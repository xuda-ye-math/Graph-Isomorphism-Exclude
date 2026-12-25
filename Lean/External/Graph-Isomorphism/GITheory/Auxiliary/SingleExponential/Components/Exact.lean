module

public import GITheory.Auxiliary.SingleExponential.Components.Leaves

@[expose] public section

/-!
# Membership in endpoint prescriptions

For a specified physical multiplier these are exact tests. In the
target test the product uses the source witness first and the target
witness at the destination second.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Leaves

theorem target_iff {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (z : Z) (g : G) (a : (C (c z))ˣ) :
    a ∈ D.T z g ↔
      (a * (M.mul (D.step z g) (ρ.act_one _) (D.U z g) (D.V (σ.act z g)))⁻¹).val ∈ D.K z := by
  let b := M.send (D.step z g) (D.V (σ.act z g)) * M.twist (D.step z g) (ρ.act_one _)
  have e (u : (C (c z))ˣ) :
      M.mul (D.step z g) (ρ.act_one _) u (D.V (σ.act z g)) = u * b :=
    mul_assoc _ _ _
  constructor
  · rintro ⟨u,hu,rfl⟩
    dsimp only
    rw [e,e,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact hu
  · intro h
    refine ⟨a * b⁻¹,?_,by dsimp only; rw [e,inv_mul_cancel_right]⟩
    rw [e,mul_inv_rev,← mul_assoc] at h
    exact h

end GI.Auxiliary.SingleExponential.Operators.Leaves

namespace GI.Auxiliary.SingleExponential.Components.Endpoints

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {x y : W}

namespace Witnesses

variable (s : Witnesses P R x y) (o : Orbit P R) (i : o.Index) {g : G} {p r : Wˣ}

theorem source_left (h : ∀ j, left P R x (o.addr j) ≠ ⊤) (hr : R.allows g r) :
    onLeft P R (o.value x i) (o.value x (o.action.act i g)) g r ↔
      R.correction (o.addr i).1 hr ∈ (s.onFirst o h).S i g :=
  left_iff (s.moves o i g) hr

theorem source_right (h : ∀ j, right P R x (o.addr j) ≠ ⊤) (hp : P.allows g p) :
    onRight P R (o.value x i) (o.value x (o.action.act i g)) g p ↔
      P.correction (o.addr i).2 hp ∈ (s.onSecond o h).S i g :=
  right_iff (s.moves o i g) hp

theorem target_left (h : ∀ j, left P R x (o.addr j) ≠ ⊤) (hr : R.allows g r) :
    onLeft P R (o.value x i) (o.value y (o.action.act i g)) g r ↔
      R.correction (o.addr i).1 hr ∈ (s.onFirst o h).T i g := by
  rw [Leaves.target_iff]
  dsimp only [onFirst]
  rw [← R.correction_mul]
  have e := (s.moves o i g).mul (s.target (o.addr (o.action.act i g)))
  simpa only [mul_one,Orbit.value] using left_iff e (show R.allows (g * 1) r by rwa [mul_one])

theorem target_right (h : ∀ j, right P R x (o.addr j) ≠ ⊤) (hp : P.allows g p) :
    onRight P R (o.value x i) (o.value y (o.action.act i g)) g p ↔
      P.correction (o.addr i).2 hp ∈ (s.onSecond o h).T i g := by
  rw [Leaves.target_iff]
  dsimp only [onSecond]
  rw [← P.correction_mul]
  have e := (s.moves o i g).mul (s.target (o.addr (o.action.act i g)))
  simpa only [mul_one,Orbit.value] using right_iff e (show P.allows (g * 1) p by rwa [mul_one])

end Witnesses

end GI.Auxiliary.SingleExponential.Components.Endpoints
