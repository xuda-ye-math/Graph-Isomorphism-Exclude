module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Comparison

@[expose] public section

/-! # Exact formal action away from the normalized identity -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Coordinates GI.Vector.Coordinates.Alternating
open Equiv GI.Vector.Source.Atoms GI.Vector.Affine.Frame PiTensorProduct
open scoped TensorProduct

namespace ExactAction

open Slot
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {S : Slot F V} {J : Subgroup (Perm S.Ω)} (D : S.Extension J) (A : Fin 4 → S.Label)
    (s : formal (sets A) J → stabilizer (sets A) J)
    (hs : Function.RightInverse s (toFormal (sets A) J))

theorem factor (g : stabilizer (sets A) J) (hg : g ≠ 1) (i : Fin 4) (v : V) :
    (D.actions A i).act g (S.pieces.q (A i) v) =
      S.pieces.q (A i) (D.τ.act (original A J g) v) := by
  change Normalized.identityLift (D.raw A i) g _ = _
  rw [Normalized.identityLift,ite_eq_right hg]
  exact D.operator_eq A i g v

theorem project (x : formal (sets A) J) (hx : x ≠ 1) (z : FourthPower.Space F V) :
    (D.formalAction A s hs).act x (S.pieces.four.q A z) =
      S.pieces.four.q A (fourth F (D.τ.act (original A J (s x))) z) := by
  have hg : s x ≠ 1 := fun he => hx ((hs x).symm.trans (by rw [he,map_one]))
  unfold Slot.Extension.formalAction slotAction Normalized.quotient
  simp only [Normalized.ofProjective, Normalized.identityLift, ite_eq_right hx, Normalized.descend]
  rw [Pieces.four_apply,Pieces.four_apply,fourPositions_move]
  generalize fourPositions F V z = w
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul,map_smul,map_smul,map_smul,Pieces.project_pure,congr_tprod,
      Pieces.project_pure,Normalized.product_pure]
    exact congrArg (fun f => r • tprod F f) (funext fun i => factor D A (s x) hg i (v i))
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

end ExactAction
end GI.LogSquared.Coordinates.Native
end
