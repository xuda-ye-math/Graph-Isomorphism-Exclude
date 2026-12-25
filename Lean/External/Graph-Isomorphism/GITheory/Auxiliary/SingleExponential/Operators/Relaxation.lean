module

public import GITheory.Auxiliary.SingleExponential.Operators.Table
public import GITheory.Auxiliary.SingleExponential.Operators.Leaves
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Full relaxations in native coefficient coordinates

A system of successful generator lifts, extended to all labels, and
an identity-label transfer supply the native leaf cosets. Restricting
the scalar field keeps the same units and all singular intertwiners.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

variable {G H I : Type*} [Group G] [Group H] {ρ : RightAction G I}

variable {K C V : Type*} [Field K] [Ring C] [Algebra K C] [AddCommGroup V] [Module K V]
    {B : Coefficients K H C} {P : Anchor B V} (A : Chart ρ H) (Q : Question P)

namespace Question

variable {Q} {x y z : V} {a : H} {s t : Cˣ}

theorem transfer (ht : Q.test y z 1 t) :
    Q.test x z a s ↔ ∃ u, Q.test x y a u ∧ B.product a u t = s := by
  constructor
  · intro hs
    have h := Q.times hs (Q.inverse ht)
    rw [inv_one,mul_one] at h
    refine ⟨_,h,?_⟩
    rw [Coefficients.product,Coefficients.product,Coefficients.inverse,inv_one,
      B.send_one,map_inv,inv_mul_cancel_right]
  rintro ⟨u,hu,rfl⟩
  simpa only [mul_one] using Q.times hu ht

end Question

namespace Coefficients

variable (B)

theorem prime (p : ℕ) [NeZero p] [Algebra (ZMod p) C] (a : H) (r : ZMod p) :
    B.γ a (algebraMap (ZMod p) C r) = algebraMap (ZMod p) C r := by
  rw [← ZMod.natCast_zmod_val r,map_natCast,map_natCast]

end Coefficients

structure Relaxation (A : Chart ρ H) (Q : Question P) (x y : I → V) where
  proper : ∀ i, Q.D (x i) ≠ ⊤
  U : I → G → Cˣ
  V : I → Cˣ
  source : ∀ i g, Q.test (x i) (x (ρ.act i g)) (A.label i g) (U i g)
  target : ∀ i, Q.test (x i) (y i) 1 (V i)

variable (k : Type*) [Field k] [Algebra k K] [Algebra k C] [IsScalarTower k K C]
    (fixes : ∀ a r, B.γ a (algebraMap k C r) = algebraMap k C r)

def Chart.motion : Motion k ρ (fun _ => C) where
  pull {i _ g} _ := { __ := B.γ (A.label i g), commutes' := fixes _ }
  twist _ _ := 1
  unit _ := 1
  pull_comp {i j l g h} p _ a := by
    change B.γ (A.label i g) (B.γ (A.label j h) a) * 1 = 1 * B.γ (A.label i (g*h)) a
    rw [A.mul,p,map_mul,RingAut.mul_apply,one_mul,mul_one]
  cocycle _ _ _ := by rw [map_one]
  identity _ := by rw [map_one,mul_one]

namespace Relaxation

variable {A Q} {x y : I → V} (R : Relaxation A Q x y)

def leaves : Leaves (A.motion k fixes) ρ id where
  equivariance _ _ := rfl
  K i := (Q.D (x i)).restrictScalars k
  proper i := fun h => R.proper i (top_unique fun a _ =>
    show a ∈ (Q.D (x i)).restrictScalars k by rw [h]; trivial)
  U := R.U
  V := R.V
  identity i := by
    have h := R.source i 1
    rw [A.one,ρ.act_one] at h
    exact (Q.ratio h).mp (Q.one _)
  product i g h := by
    have u := Q.times (R.source i g) (R.source (ρ.act i g) h)
    rw [← A.mul,← ρ.act_mul] at u
    change ((B.product (A.label i g) (R.U i g) (R.U (ρ.act i g) h) * 1) *
      (R.U i (g*h))⁻¹).val ∈ Q.D (x i)
    rw [mul_one]
    exact (Q.ratio (R.source i (g*h))).mp u
  normal i g a := Q.pullback (R.source i g) a

theorem source_iff (i : I) (g : G) (s : Cˣ) :
    s ∈ (R.leaves k fixes).S i g ↔ Q.test (x i) (x (ρ.act i g)) (A.label i g) s :=
  (Q.ratio (R.source i g)).symm

theorem target_iff (i : I) (g : G) (s : Cˣ) :
    s ∈ (R.leaves k fixes).T i g ↔ Q.test (x i) (y (ρ.act i g)) (A.label i g) s := by
  rw [Question.transfer (R.target (ρ.act i g))]
  change (∃ u, u ∈ (R.leaves k fixes).S i g ∧
    B.product (A.label i g) u (R.V (ρ.act i g)) * 1 = s) ↔ _
  simp only [mul_one,R.source_iff k fixes]

end Relaxation
end GI.Auxiliary.SingleExponential.Operators
