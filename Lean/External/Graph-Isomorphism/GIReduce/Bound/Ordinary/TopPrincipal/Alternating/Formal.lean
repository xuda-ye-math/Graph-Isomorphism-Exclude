module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Action
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Atoms
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FourPieces

@[expose] public section

/-!
# Factoring the fourth power through permutations and sign

A common scalar on the four quotient maps contributes its fourth
power on the tensor. Restricting to the retained alternating factors
requires no splitting of the formal permutation image.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating.Slot.Extension

open Equiv GI.Vector.Source.Atoms GI.Vector.Affine.Frame PiTensorProduct
open scoped TensorProduct

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {S : Slot F V} {J : Subgroup (Perm S.Ω)} (D : S.Extension J) (A : Fin 4 → S.Label)

theorem complement_scalar : ComplementScalar (D.actions A) := by
  intro i g a he ha
  obtain ⟨c,hc⟩ := D.common_factor A g
  obtain ⟨d,hd⟩ := D.complement (A i) (original A J g) a he ha
  refine ⟨c*d,fun x => ?_⟩
  obtain ⟨v,rfl⟩ := S.pieces.onto (A i) x
  rw [hc,hd,Units.val_mul,mul_smul]

theorem four_factor (g : stabilizer (sets A) J) (e : V ≃ₗ[F] V)
    (h : ∃ d : Fˣ, ∀ v, D.τ.act (original A J g) v = (d : F) • e v) :
    ∃ c : Fˣ, ∀ z : FourthPower.Space F V,
      (Normalized.product (D.actions A)).act g (S.pieces.four.q A z) =
        (c : F) • S.pieces.four.q A (fourth F e z) := by
  obtain ⟨c,hc⟩ := D.common_factor A g
  obtain ⟨d,hd⟩ := h
  have he (i : Fin 4) (v : V) :
      (D.actions A i).act g (S.pieces.q (A i) v) =
        ((c*d : Fˣ) : F) • S.pieces.q (A i) (e v) := by
    rw [hc,hd,map_smul,Units.val_mul,mul_smul]
  refine ⟨(c*d)^4,fun z => ?_⟩
  rw [Pieces.four_apply,Pieces.four_apply,fourPositions_move]
  generalize fourPositions F V z = w
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul,map_smul,map_smul,map_smul,Pieces.project_pure,congr_tprod,
      Pieces.project_pure,Normalized.product_pure]
    rw [show (fun i => (D.actions A i).act g (S.pieces.q (A i) (v i))) =
      (fun i => ((c*d : Fˣ) : F) • S.pieces.q (A i) (e (v i))) from funext (fun i => he i _)]
    rw [MultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Units.val_pow_eq_pow_val,smul_comm]
    simp only [RingHom.id_apply]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]

variable (s : formal (sets A) J → stabilizer (sets A) J)
  (hs : Function.RightInverse s (toFormal (sets A) J))

abbrev formalAction := slotAction (D.actions A) (D.complement_scalar A) s hs
abbrev retainedOperators := retainedAction (D.actions A) (D.complement_scalar A) s hs D.full

theorem formal_factor (g : stabilizer (sets A) J) (e : V ≃ₗ[F] V)
    (h : ∃ d : Fˣ, ∀ v, D.τ.act (original A J g) v = (d : F) • e v) :
    ∃ c : Fˣ, ∀ z : FourthPower.Space F V,
      (D.formalAction A s hs).act (toFormal (sets A) J g) (S.pieces.four.q A z) =
        (c : F) • S.pieces.four.q A (fourth F e z) := by
  obtain ⟨c,hc⟩ := slot_factor (D.actions A) (D.complement_scalar A) s hs g
  obtain ⟨d,hd⟩ := D.four_factor A g e h
  exact ⟨c*d,fun z => by rw [formalAction,hc,hd,Units.val_mul,mul_smul]⟩

theorem retained_factor (g : stabilizer (sets A) J)
    (hg : toFormal (sets A) J g ∈ GI.Vector.Source.Atoms.retained (sets A) J) (e : V ≃ₗ[F] V)
    (h : ∃ d : Fˣ, ∀ v, D.τ.act (original A J g) v = (d : F) • e v) :
    ∃ c : Fˣ, ∀ z : FourthPower.Space F V,
      (D.retainedOperators A s hs).act (retainedEquiv (sets A) J D.full ⟨_,hg⟩)
        (S.pieces.four.q A z) = (c : F) • S.pieces.four.q A (fourth F e z) := by
  obtain ⟨c,hc⟩ := GI.Vector.Source.Atoms.retained_factor (D.actions A)
    (D.complement_scalar A) s hs D.full g hg
  obtain ⟨d,hd⟩ := D.four_factor A g e h
  exact ⟨c*d,fun z => by rw [retainedOperators,hc,hd,Units.val_mul,mul_smul]⟩

end GI.Vector.Coordinates.Alternating.Slot.Extension
