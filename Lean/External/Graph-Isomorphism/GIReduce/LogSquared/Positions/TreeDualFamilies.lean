module

public import GIReduce.LogSquared.Positions.TreeDualScale

@[expose] public section

/-!
# Uniform count independent of the model chosen during search
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open GI.Simple GI.LogSquared.Models
variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {r w d : ℕ}

open Module Matrix GI.Orthogonal
open scoped MatrixGroups

theorem large_price (hl : 2^(sectionBits r) < Nat.card T) (hw : w ≤ r)
    (hd : EmbedsSym d T) (hb : d ≤ 2^w) (h : Large T) :
    Nat.card (Outer T)^r.sqrt ≤ 2^(1024*outerExponent*w) := by
  cases h with
  | @linear n F _ _ e s =>
    obtain ⟨p,hp,_⟩ := GI.LogSquared.Models.quotient e
    have ht := (Nat.card_le_card_of_surjective _ hp).trans
      (Nat.card_le_card_of_injective (fun g : SL(n,F) => g.val) Subtype.val_injective)
    rw [Matrix.card_matrix,Nat.card_fin] at ht
    exact model_price hl hw hd hb s (linear_outer s.dimension e) ht
  | @symplectic n F _ _ e s =>
    obtain ⟨p,hp,_⟩ := GI.LogSquared.Models.quotient e
    have ht := (Nat.card_le_card_of_surjective _ hp).trans
      (Nat.card_le_card_of_injective (fun g : symplecticGroup (Fin n) F => g.val)
        Subtype.val_injective)
    rw [Matrix.card_matrix,Nat.card_sum,Nat.card_fin,← two_mul] at ht
    exact model_price hl hw hd hb s (symplectic_outer s.dimension e) ht
  | @unitary n F _ _ _ hu e s =>
    obtain ⟨p,hp,_⟩ := GI.LogSquared.Models.quotient e
    have ht := (Nat.card_le_card_of_surjective _ hp).trans
      (Nat.card_le_card_of_injective (fun g : specialUnitaryGroup (Fin n) F => g.val)
        Subtype.val_injective)
    rw [Matrix.card_matrix,Nat.card_fin] at ht
    exact model_price hl hw hd hb s (unitary_outer s.dimension hu e) ht
  | @orthogonal F V _ _ _ _ _ Q hQ hb' e s =>
    obtain ⟨p,hp,_⟩ := GI.LogSquared.Models.quotient e
    let _ : Finite (omegaGroup Q) := Finite.of_injective (fun g : omegaGroup Q => g.val.toFun)
      (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
    let _ := Module.Finite.of_finite (R := F) (M := V)
    have ht := Simple.linear_order (fun g : omegaGroup Q => g.val.toLinearMap)
      (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) p hp
    rw [natCard_eq_pow_finrank (K := F) (V := V),← pow_mul] at ht
    exact model_price hl hw hd hb s (orthogonal_outer Q hQ hb' e s.dimension) ht

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

