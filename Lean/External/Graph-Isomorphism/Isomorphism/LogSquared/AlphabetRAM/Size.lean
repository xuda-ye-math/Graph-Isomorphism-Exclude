module

public import Isomorphism.LogSquared.AlphabetRAM.Detect
public import GITheory.FPT.Vector
public import GITheory.Vector.Source.Transitive.Minimum

@[expose] public section

/-! # An absolute bound for the element branch -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


open GI.Simple

namespace Elements

def cost : ℕ := max (16 * Nat.factorial 8) (Scales.vectorPadFactor * 17408)

variable {T : Type} [Group T] [Finite T] {t : ℕ}

omit [Finite T] in
theorem tiny (ha : NaturalAlternating T) (hs : ¬ large T) :
    Nat.card T ≤ Nat.factorial 8 := by
  obtain ⟨j,_,⟨e⟩⟩ := ha
  have hj : j ≤ 8 := by
    by_contra! h
    exact hs ⟨j,h,⟨e⟩⟩
  rw [Nat.card_congr e.toEquiv]
  apply le_trans (alternatingGroup (Fin j)).card_le_card_group
  rw [Nat.card_perm,Nat.card_fin]
  exact Nat.factorial_le hj

theorem tiny_aut (s : Scales) (h : Nat.card T ≤ Nat.factorial 8) :
    Nat.card (MulAut T) ≤ s.P ^ cost := by
  have hc : Nat.card (MulAut T) ≤ Nat.card (T → T) :=
    Nat.card_le_card_of_injective (fun e : MulAut T => (e : T → T))
      (fun _ _ he => MulEquiv.ext (congrFun he))
  rw [Nat.card_fun] at hc
  have h₂ : 2 ≤ s.P := (show 2 ≤ s.d + 2 by omega).trans s.degree_le_P
  have hb : Nat.card T ≤ s.P ^ 16 := (h.trans
    (by decide : Nat.factorial 8 ≤ 2^16)).trans (Nat.pow_le_pow_left h₂ _)
  apply (hc.trans (Nat.pow_le_pow_left hb _)).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right s.P_pos
    ((Nat.mul_le_mul_left 16 h).trans (le_max_left _ _))

theorem unpad {s : Scales} {x j : ℕ} (hd : 5 ≤ s.d) (h : x ≤ s.vectorPad.P ^ j)
    (hj : Scales.vectorPadFactor * j ≤ cost) : x ≤ s.P ^ cost := by
  apply (h.trans (Nat.pow_le_pow_left (s.vectorPad_P hd) j)).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right s.P_pos hj

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem aut_bound (main : GI.CFSG) (e : EmbedsSym t T) (h : ¬ large T) :
    Nat.card (MulAut T) ≤ (Scales.mk t).P ^ cost := by
  by_cases ha : NaturalAlternating T
  · exact tiny_aut _ (tiny ha h)
  have ht := (five_le_minIndex (T := T)).trans (minIndex_le_of_embedsSym e)
  exact unpad (s := Scales.mk t) (j := 17408) ht
    (main.vector_aut_all (s := Scales.mk t) e ha) (le_max_right _ _)

theorem card_bound (main : GI.CFSG) (e : EmbedsSym t T) (h : ¬ large T) :
    Nat.card T ≤ (Scales.mk t).P ^ cost :=
  (Nat.card_le_card_of_injective MulAut.conj conj_injective).trans (aut_bound main e h)

theorem order (main : GI.CFSG) (e : EmbedsSym t T) (h : ¬ large T) :
    minIndex T ≤ t ∧ Nat.card (MulAut T) ≤ (Scales.mk (minIndex T)).P ^ cost ∧
    Nat.card T ≤ (Scales.mk t).P ^ cost :=
  ⟨minIndex_le_of_embedsSym e,aut_bound main (embeds_minIndex T) h,card_bound main e h⟩

end Elements

end GI.LogSquared.Alphabet
end
