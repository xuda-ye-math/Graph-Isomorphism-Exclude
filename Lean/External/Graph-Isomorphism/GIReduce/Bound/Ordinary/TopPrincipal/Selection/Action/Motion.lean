module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Projective
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Factors
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Presentation
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Transport

@[expose] public section

/-!
# Conjugation intertwines the selected projective actions

The ambient right action moves a matrix backwards along the slot
permutation. The conjugation on the covering subgroups is exact.
Only descent to the simple quotients introduces a scalar.
-/

namespace GI.Vector.Affine.Frame.Selection.Presentation

open Module GI.FiniteAlgebra GI.Vector.Coordinates

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E)

abbrev Actions := ∀ i, (z.family.slot i).Action (S.f i)

theorem actions_nonempty (he : IsField (N.action.intertwiners ⊤)) :
    Nonempty S.Actions := by
  apply Classical.nonempty_pi.mpr
  exact fun i => (z.family.slot i).action_nonempty he (S.f i) (S.hi i) (S.hr i)

variable (A : S.Actions) (g : N.G) (i : z.family.I)

theorem linear_motion (u : z.family.U i) (x : S.V (z.π g i)) :
    S.lift g i ((A (z.π g i)).linear.act (z.slotEquiv g i u) x) =
      (A i).linear.act u (S.lift g i x) := by
  have h : LinearEquiv.conjAlgEquiv E (S.lift g i)
      ((A (z.π g i)).linear.act (z.slotEquiv g i u)) = (A i).linear.act u := by
    apply S.hi i
    rw [S.realizes, (A _).exact, (A i).exact, LinearRight.onEnd_act, z.slotEquiv_val]
    rw [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  rw [← h]
  change _ = S.lift g i ((A (z.π g i)).linear.act (z.slotEquiv g i u)
    ((S.lift g i).symm (S.lift g i x)))
  rw [LinearEquiv.symm_apply_apply]

theorem projective_motion (t : z.family.T i) :
    ∃ c : Eˣ, ∀ x, S.lift g i
        ((A (z.π g i)).projective.act (z.factorEquiv g i t) x) =
      (c : E) • (A i).projective.act t (S.lift g i x) := by
  obtain ⟨u, rfl⟩ := (z.family.slot i).onto t
  obtain ⟨b, hb⟩ := (A (z.π g i)).agrees (z.slotEquiv g i u)
  obtain ⟨c, hc⟩ := (A i).agrees u
  refine ⟨b*c⁻¹, fun x => ?_⟩
  rw [z.factorEquiv_apply, hb, map_smul, S.linear_motion A g i u x, hc,
    ← mul_smul, ← Units.val_mul, inv_mul_cancel_right]

theorem alternating_motion {Ω Δ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Δ] [DecidableEq Δ]
    (σ : alternatingGroup Ω →* z.family.T (z.π g i)) (τ : alternatingGroup Δ →* z.family.T i)
    (e : Ω ≃ Δ) (h : ∀ a, σ a = z.factorEquiv g i (τ (e.altCongrHom a))) :
    Alternating.Intertwines ((A (z.π g i)).projective.comap σ)
      ((A i).projective.comap τ) e (S.lift g i) := by
  intro a
  simp only [ProjectiveRight.comap, h]
  exact S.projective_motion A g i _

end GI.Vector.Affine.Frame.Selection.Presentation
