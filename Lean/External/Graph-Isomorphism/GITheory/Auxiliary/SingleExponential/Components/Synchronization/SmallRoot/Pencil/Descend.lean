module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Witness
public import GITheory.Auxiliary.SingleExponential.Operators.Relaxation

@[expose] public section

/-!
# Descending successful comparisons to one rule per center

Choose any occurrence of each center. The first test in a product
ends at a possibly different occurrence of the middle center. Change
the second test to that occurrence before composing.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module


variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {g h : G}
variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    {L : Place M b α o t}
variable {K V : Type} [Field K] [Algebra K (C b)] [Algebra F K] [IsScalarTower F K (C b)]
    [AddCommGroup V] [Module K V]
    {P : Anchor (Coefficients.constant (K := K) (G := α.stabilizer o) (C := C b)) V}
    {Q : Question P} {X Y Z : Fin m → V}

variable {J : Type} {σ : RightAction G J} {c : J → I}

structure Descent (L : Place M b α o t) (Q : Question P) (X Y : Fin m → V)
    (σ : RightAction G J) (c : J → I) where
  step : ∀ z g, ρ.act (c z) g = c (σ.act z g)
  point : ∀ z, Occurrence ρ b t (c z)
  U : ∀ z, G → (C (c z))ˣ
  V : ∀ z, (C (c z))ˣ
  source : ∀ z g, Accepted L Q X X (point z) (step z g) (U z g)
  target : ∀ z, Accepted L Q X Y (point z) (ρ.act_one _) (V z)
  stable : Covariant L Q X Y
  proper : ∀ u, Q.D (X u) ≠ ⊤

namespace Descent

variable (D : Descent L Q X Y σ c)

theorem proper_at (z : J) : algebra (M := M) Q X (D.point z) ≠ ⊤ := by
  intro h
  apply D.proper (D.point z).idx
  apply top_unique
  intro x _
  obtain ⟨v,rfl⟩ := (M.pull (D.point z).atCenter).surjective x
  exact (mem_algebra (M := M) Q X (D.point z) v).mp (by rw [h]; trivial)

def leaves : Leaves M σ c where
  equivariance z g := (D.step z g).symm
  K z := algebra (M := M) Q X (D.point z)
  proper := D.proper_at
  U := D.U
  V := D.V
  identity z := by
    have h : c (σ.act z 1) = c z := congrArg c (σ.act_one z)
    have e (i : I) (hi : i = c z) (p : ρ.act (c z) 1 = i) :
        Accepted L Q X X (D.point z) p (M.unit (c z)) := by
      subst i
      exact Accepted.identity L Q X (D.point z)
    exact Accepted.ratio D.stable (e _ h _) (D.source z 1)
  product z g h := by
    have u := D.source z g
    have v := D.stable.source _ (L.next (D.point z) (D.step z g)) _ _
      (D.source (σ.act z g) h)
    have w := u.product v
    have key (i j : I) (p : ρ.act (c z) (g*h) = i) (q : ρ.act (c z) (g*h) = j)
        (a : (C (c z))ˣ) (ha : Accepted L Q X X (D.point z) p a) :
        Accepted L Q X X (D.point z) q a := by
      subst i j
      exact ha
    exact Accepted.ratio D.stable (key _ _ _ _ _ w) (D.source z (g*h))
  normal z g x := Accepted.normal D.stable (D.source z g) (D.point _) x

theorem source_mem (z : J) (u : (C (c z))ˣ)
    (h : Accepted L Q X X (D.point z) (D.step z g) u) :
    u ∈ D.leaves.S z g := h.ratio D.stable (D.source z g)

theorem target_mem (z : J) (u : (C (c z))ˣ)
    (h : Accepted L Q X Y (D.point z) (D.step z g) u) :
    u ∈ D.leaves.T z g := by
  let v := D.V (σ.act z g)
  let m := M.mul (D.step z g) (ρ.act_one _) (D.U z g) v
  have w := D.stable.target _ (L.next (D.point z) (D.step z g)) _ (D.target (σ.act z g))
  have a : Accepted L Q X Y (D.point z) (D.step z g) m := by
    have e := (D.source z g).product w
    simpa only [mul_one] using e
  refine ⟨u * m⁻¹ * D.U z g, ?_, ?_⟩
  · change (u * m⁻¹ * D.U z g * (D.U z g)⁻¹).val ∈ algebra (M := M) Q X (D.point z)
    rw [mul_inv_cancel_right]
    exact h.ratio D.stable a
  · change M.mul (D.step z g) (ρ.act_one _) _ v = _
    rw [Motion.mul,mul_assoc (u*m⁻¹) (D.U z g),mul_assoc]
    exact inv_mul_cancel_right u m

end Descent

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
