module

public import GIReduce.Table.Fixed.Joint.Bounds

@[expose] public section

/-!
# Numbered labels from explicit simple coordinates

The order test also accepts alternating factors of sufficiently small
order. There is no need to recognize such factors. Their automorphism
group has order at most twice that of the simple factor.
-/

namespace GI.Tables.Fixed.Joint

open GI.ChiefStep GI.Simple

variable {H : Type} [Group H] {s d N a b : ℕ} {x : Section d s H}

structure NumberedFactor (x : Section d s H) where
  T : Type
  [group : Group T]
  [simple : IsSimpleGroup T]
  [perfect : Group.IsPerfect T]
  count : ℕ
  positive : 1 ≤ count
  coordinates : sectionGroup x.B x.U ≃* (Fin count → T)
  size : ℕ
  number : T ≃ Fin size

attribute [instance] NumberedFactor.group NumberedFactor.simple NumberedFactor.perfect

namespace NumberedFactor

variable (z : NumberedFactor x) (bound : SmallPresentations.{0} d (Scales.mk d).P a b)

instance : Finite z.T := Finite.of_injective z.number z.number.injective

include bound in
theorem small_of_other (ho : ¬ NaturalAlternating z.T) :
    z.size ≤ (Scales.mk d).P ^ sparseExponent a b := by
  have he := (bound.sparse (x.embeds z.coordinates z.positive) ho).1
  rwa [Nat.card_congr z.number,Nat.card_fin] at he

variable (small : z.size ≤ (Scales.mk d).P ^ sparseExponent a b)

include bound small in
theorem aut :
    Nat.card (MulAut z.T) ≤ (Scales.mk d).P ^ (sparseExponent a b + 1) := by
  by_cases ho : NaturalAlternating z.T
  · obtain ⟨n,hn,⟨e⟩⟩ := ho
    have hi : Nat.card (inner z.T) ≤ Nat.card z.T :=
      Nat.card_le_card_of_surjective _ MulAut.conj.rangeRestrict_surjective
    have ht : Nat.card (Outer z.T) = 2 :=
      (Nat.card_congr (outerCongr e).toEquiv).trans
        (alternating_outer_card (by rwa [Nat.card_fin]))
    rw [Nat.card_congr z.number,Nat.card_fin] at hi
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner z.T),Nat.pow_succ']
    exact Nat.mul_le_mul (ht.le.trans (Scales.mk d).two_le_P) (hi.trans small)
  exact (bound.sparse (x.embeds z.coordinates z.positive) ho).2.trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (Nat.le_succ _))

def labels : x.Labels :=
  (Sparse.columnBy z.number z.coordinates z.positive
    ((Scales.mk d).P ^ (sparseExponent a b + 1)) (.inl (z.aut bound small))).labels

theorem shape (hn : 16 ≤ N) (hs : Factor.ShortPower x.B x.U N) :
    Shape (z.labels bound small) N (sparseExponent a b + 1) := by
  have hw := x.width z.coordinates hs
  exact ⟨Shape.points hn hw (small.trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (Nat.le_succ _))),
    Shape.sparse hn hw (by omega)⟩

end NumberedFactor

end GI.Tables.Fixed.Joint
