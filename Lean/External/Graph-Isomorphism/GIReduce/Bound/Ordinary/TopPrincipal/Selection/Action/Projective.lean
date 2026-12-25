module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Linear

@[expose] public section

/-!
# Projective descent of a selected slot

Representatives of the simple quotient differ by scalar operators.
Each choice yields a projective right action with the same invariant
subspaces. The formula for arbitrary lifts is retained for transport
between distinct slots.
-/

namespace GI.Vector.Affine.Frame.SelectedSlot

open GI.FiniteAlgebra Module TensorProduct

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (s : SelectedSlot N)
    {E : Type} [Field E] [Algebra N.powerBase.K E]
    (f : End E (Fin n → E) →ₐ[E] End E (E ⊗[N.powerBase.K] N.V))

structure Action where
  linear : LinearRight E s.U (Fin n → E)
  projective : ProjectiveRight E s.T (Fin n → E)
  exact : ∀ u, f (linear.act u) = (FourthPower.change E N.powerBase.representation).act u.val
  full : linear.operators = ⊤
  agrees : ∀ u, ∃ c : Eˣ, ∀ x, projective.act (s.π u) x = (c : E) • linear.act u x
  simple : ∀ U : Submodule E (Fin n → E), (∀ g, ∀ v ∈ U, projective.act g v ∈ U) →
    U = ⊥ ∨ U = ⊤
  faithful : ∀ g, (∃ c : Eˣ, ∀ x, projective.act g x = (c : E) • x) → g = 1

section Quotient
omit [Algebra N.powerBase.K E]

variable (ρ : LinearRight E s.U (Fin n → E))
    (hc : ∀ u : s.U, s.π u = 1 ↔ ∃ c : Eˣ, ∀ x, ρ.act u x = (c : E) • x)
    (l : s.T → s.U) (hl : Function.RightInverse l s.π)

include hc in
theorem proportional (u v : s.U) (huv : s.π u = s.π v) :
    ∃ c : Eˣ, ∀ x, ρ.act u x = (c : E) • ρ.act v x := by
  obtain ⟨c, h⟩ := (hc (v⁻¹*u)).mp (by rw [map_mul, map_inv, huv, inv_mul_cancel])
  refine ⟨c, fun x => ?_⟩
  rw [← h, ← ρ.act_mul, mul_inv_cancel_left]

def descend : ProjectiveRight E s.T (Fin n → E) where
  act g := ρ.equiv (l g)
  act_mul g h := by
    obtain ⟨c, ht⟩ := s.proportional ρ hc (l (g*h)) (l g * l h)
      (by rw [map_mul s.π, hl, hl, hl])
    exact ⟨c, fun x => (ht x).trans (congrArg ((c : E) • ·) (ρ.act_mul _ _ _))⟩

theorem descend_agrees (u : s.U) :
    ∃ c : Eˣ, ∀ x, (s.descend ρ hc l hl).act (s.π u) x = (c : E) • ρ.act u x :=
  s.proportional ρ hc _ _ (hl _)

theorem descend_simple (hs : ρ.Simple) (U : Submodule E (Fin n → E))
    (hU : ∀ g, ∀ v ∈ U, (s.descend ρ hc l hl).act g v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  apply hs U
  rintro u _ ⟨v, hv, rfl⟩
  obtain ⟨c, he⟩ := s.descend_agrees ρ hc l hl u
  have h := U.smul_mem ((c⁻¹ : Eˣ) : E) (hU (s.π u) v hv)
  rwa [he, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h

end Quotient

theorem action_nonempty (he : IsField (N.action.intertwiners ⊤))
    (f : End E (Fin n → E) →ₐ[E] End E (E ⊗[N.powerBase.K] N.V))
    (hi : Function.Injective f)
    (hr : f.range = Algebra.adjoin E (Set.range fun u : s.U =>
      (FourthPower.change E N.powerBase.representation).act u.val)) :
    Nonempty (s.Action f) := by
  obtain ⟨ρ, hρ⟩ := s.linear_exists f hi hr
  obtain ⟨l, hl⟩ := s.onto.hasRightInverse
  have hc := s.scalar_iff f hi ρ hρ he
  refine ⟨⟨ρ, s.descend ρ hc l hl, hρ, s.full_operators f hi hr ρ hρ,
    s.descend_agrees ρ hc l hl, s.descend_simple ρ hc l hl (s.linear_simple f hi hr ρ hρ),
    ?_⟩⟩
  intro g hg
  exact (hl g).symm.trans ((hc (l g)).mpr hg)

end GI.Vector.Affine.Frame.SelectedSlot
