module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Scheme

@[expose] public section

/-!
# Realizing a scheme by a separating family

On the projected tensor the induced motion acts with precisely the
same overall scalar as on the source. The kernel transport hypothesis
is local to one slot. Separation and surjectivity of every output
hold on the full representation.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme

open GI.FiniteAlgebra Module PiTensorProduct
open scoped TensorProduct

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U} {D : Decomposition ρ} (S : D.Scheme)
    {a b : Pieces.Label S.pieces} {g : G}

def projection (a : Pieces.Label S.pieces) : U →ₗ[F] Pieces.Output S.pieces a :=
  (Pieces.project S.pieces a).comp D.e.toLinearMap

theorem onto (a : Pieces.Label S.pieces) : Function.Surjective (S.projection a) :=
  (Pieces.onto_product S.pieces a).comp D.e.surjective

theorem joint : Function.Injective (fun v a => S.projection a v) :=
  fun _ _ h => D.e.injective (Pieces.joint_product S.pieces h)

theorem step (hg : S.labels.act a g = b) (c : Fˣ)
    (hc : ∀ v, D.e (ρ.act g v) = (c : F) • D.motion.operator g (D.e v)) (v : U) :
    S.projection b (ρ.act g v) = (c : F) • S.map g hg (S.projection a v) := by
  simp only [projection,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hc,map_smul,S.map_project]

abbrev family : Family ρ where
  I := Pieces.Label S.pieces
  labels := S.labels
  W := Pieces.Output S.pieces
  q := S.projection
  onto := S.onto
  joint := S.joint
  carry a g v h := by
    obtain ⟨c,hc⟩ := D.acts g
    rw [S.step rfl c hc,h,map_zero,smul_zero]

theorem transfer (hg : S.labels.act a g = b) (c : Fˣ)
    (hc : ∀ v, D.e (ρ.act g v) = (c : F) • D.motion.operator g (D.e v))
    (w : Pieces.Output S.pieces a) :
    S.family.transfer g hg w = (c : F) • S.map g hg w := by
  obtain ⟨x,rfl⟩ := S.onto a w
  exact (S.family.transfer_eq hg x).trans (S.step hg c hc x)

theorem number : Fintype.card S.family.I = ∏ x, Fintype.card (S.pieces x).I := by
  exact Fintype.card_pi

theorem count (r : ℕ)
    (hr : ∀ x, Fintype.card (S.pieces x).I ≤ finrank F (D.V x) ^ r) :
    Fintype.card S.family.I ≤ finrank F U ^ r := by
  rw [S.number,D.dimensions,← Finset.prod_pow]
  exact Finset.prod_le_prod (fun _ _ => hr _)

end GI.Vector.Coordinates.Decomposition.Scheme
