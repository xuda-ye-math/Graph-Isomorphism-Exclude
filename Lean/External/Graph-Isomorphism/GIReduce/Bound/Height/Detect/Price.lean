module

public import GIReduce.Bound.Height.Detect.Recognize
public import GIReduce.Bound.Height.Step

@[expose] public section

/-!
# Computing the price and the type of every simple projection

In degrees five through eight the order bits give exactly the same
price and type as the alternating formula. In all larger alternating
degrees the certified label orbit gives the natural degree. No
classification or bound on automorphisms enters either computation.
-/

namespace GI.Height.Compute

open Service

variable {G X : Type} [Group G]

theorem short_price (h : letters G < 9) :
    price G = multiplier * cap (Nat.log 2 (Nat.card G)) ∧
      (TypeI G ↔ Nat.log 2 (Nat.card G) < cutoff) := by
  by_cases hv : 5 ≤ letters G
  · obtain ⟨e⟩ := (letters_mem hv).2
    have : Nontrivial (Fin (letters G)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have he : Nat.card G = (letters G).factorial / 2 := by
      rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
    have hb : Alternating.orderBits (letters G) ≤ 15 := by
      apply (Nat.log_mono_right (b := 2) (Nat.div_le_div_right
        (Nat.factorial_le (show letters G ≤ 8 by omega)))).trans
      decide
    have hu := Alternating.lower (show 2 ≤ letters G by omega)
    have ha : Alternating.massAt (letters G) = Alternating.orderBits (letters G) := by
      rw [Alternating.massAt,min_eq_left (by unfold altCost; omega)]
    have ht : Alternating.TypeI (letters G) := by
      rw [Alternating.TypeI,ha]
      omega
    rw [price_alt hv e,typeI_alt hv e,he,Alternating.price,Alternating.raw_eq ht,ha]
    change _ = multiplier * cap (Alternating.orderBits (letters G)) ∧
      (Alternating.TypeI (letters G) ↔ Alternating.orderBits (letters G) < cutoff)
    rw [cap.small (by have := slopeSq_ge; omega)]
    exact ⟨rfl,iff_of_true ht (by have := cutoff_ge; omega)⟩
  rw [price,rawPrice,TypeI,ite_eq_right hv,ite_eq_right hv]
  exact ⟨rfl,Iff.rfl⟩

variable [IsSimpleGroup G] [Group.IsPerfect G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

noncomputable def fee : Fee G := by
  match he : Detect.recognize D s hs with
  | none =>
    let bits := Nat.log 2 (D.order s)
    have hbits : bits = Nat.log 2 (Nat.card G) :=
      congrArg (Nat.log 2) (Tables.Fixed.Recognition.order_eq D s hs)
    obtain ⟨hp,ht⟩ := short_price ((Detect.recognize_none D s hs).mp he)
    exact ⟨multiplier * cap bits,by rw [hbits,hp],decide (bits < cutoff),
      by rw [decide_eq_true_eq,hbits,ht]⟩
  | some v =>
    exact ⟨Alternating.price v,by
      obtain ⟨hv,⟨e⟩⟩ := (Detect.recognize_iff D s hs).mp he
      exact (price_alt (by omega) e).symm,decide (Alternating.TypeI v),by
        obtain ⟨hv,⟨e⟩⟩ := (Detect.recognize_iff D s hs).mp he
        rw [decide_eq_true_eq,typeI_alt (by omega : 5 ≤ v) e]⟩

noncomputable def pricer : Pricer := fun d t ht => fee d t ht

end GI.Height.Compute
