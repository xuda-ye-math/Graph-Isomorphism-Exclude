module

public import GIMachine.Quartic.Aligned.Joined.Read
public import GIMachine.Quartic.Aligned.Common.Price

@[expose] public section

/-!
# Bounds on all preparation words

No semantic hypothesis on the replies occurs in the length estimates.
The bounds therefore cover invalid cosets and both empty branches.
-/

namespace GI.RAM.QuarticJoined.Layout

open GI.Faithful

variable (D : Layout) (tail : Bits) (z l r : D.Coset)

def unitCost := ((D.header tail).length+D.s+D.n+2)^5

theorem positive : 1 ≤ D.unitCost tail :=
  Nat.one_le_pow _ _ (by omega)

theorem header_bound : (D.header tail).length ≤ D.unitCost tail :=
  (show (D.header tail).length ≤ (D.header tail).length+D.s+D.n+2 by omega).trans
    (Nat.le_self_pow (by decide : 5 ≠ 0) _)

theorem single_bound : cosetBound D.t ≤ D.unitCost tail :=
  (coset_bound _).trans (Nat.pow_le_pow_left (by unfold t; omega) _)

theorem double_bound : cosetBound D.size ≤ 32*D.unitCost tail := by
  have h := (coset_bound D.size).trans (Nat.pow_le_pow_left
    (show D.size+2 ≤ 2*((D.header tail).length+D.s+D.n+2) by unfold size t; omega) 5)
  rw [Nat.mul_pow] at h
  exact h

theorem state_bound (hz : z.generators.length ≤ D.size^2) :
    (D.state tail z).length ≤ 35*D.unitCost tail := by
  have h : (D.cosetWord z).length ≤ 32*D.unitCost tail :=
    (present_bound D.M z hz).trans (D.double_bound tail)
  have := D.header_bound tail
  have := D.positive tail
  rw [state,List.length_append,Driver.frame_length]
  omega

theorem normalized_bound : (D.normalized tail z).length ≤ 35*D.unitCost tail := by
  have h : ((Payload.cosetCodec D.size).put (D.grow z)).length ≤ 32*D.unitCost tail :=
    (Payload.coset_length _ (D.grow_short z)).trans (D.double_bound tail)
  have := D.header_bound tail
  have := D.positive tail
  rw [normalized,List.length_append,Driver.frame_length]
  omega

theorem small_bound : (D.smallWord z l).length ≤ D.unitCost tail := by
  apply le_trans _ (D.single_bound tail)
  apply Payload.coset_length
  conv_rhs => rw [pow_two,← Nat.card_fin D.t]
  exact compressGenerators_length (MonoidHom.id (Perm D.t)) Function.injective_id _

theorem pair_bound (hz : z.generators.length ≤ D.size^2) :
    (D.finalPair tail z l r).length ≤ 75*D.unitCost tail := by
  have := D.state_bound tail z hz
  have := D.small_bound tail z l
  have := D.small_bound tail z r
  have := D.positive tail
  rw [finalPair,List.length_append,List.length_append,Driver.frame_length,Driver.frame_length]
  omega

theorem flag_bound : D.indicator z l ≤ 1 := by
  unfold indicator First.Image.bit
  split <;> decide

theorem select_bound (a b : D.Reply) (hz : z.generators.length ≤ D.size^2) :
    (D.select tail z a b).length ≤ 373*D.unitCost tail := by
  have := D.positive tail
  have he : [false].length ≤ 373*D.unitCost tail := by simp; omega
  cases a with
  | none => exact he
  | some a =>
    cases b with
    | none => exact he
    | some b =>
      rw [select,Choice.wire_length]
      change 1+D.indicator z a+D.indicator z b+2*(D.normalized tail a).length+
        2*(D.normalized tail b).length+(D.finalPair tail z a b).length+6 ≤ _
      have := D.flag_bound z a
      have := D.flag_bound z b
      have := D.normalized_bound tail a
      have := D.normalized_bound tail b
      have := D.pair_bound tail z a b hz
      omega

theorem reply_bound (a : D.Reply) (ha : Tables.Compact D.size a) :
    (D.view a).length ≤ 32*D.unitCost tail+1 :=
  (GI.RAM.Quartic.Aligned.Common.response_length D.M.action a ha).trans
    (Nat.add_le_add_right (D.double_bound tail) _)

theorem after_bound (a b : D.Reply) (hz : z.generators.length ≤ D.size^2)
    (ha : Tables.Compact D.size a) (hb : Tables.Compact D.size b) :
    (D.after tail z a b).length + 1 ≤ 250*D.unitCost tail := by
  have := D.state_bound tail z hz
  have := D.reply_bound tail a ha
  have := D.reply_bound tail b hb
  have := D.positive tail
  simp only [after,before,List.length_append,Driver.frame_length]
  omega

end GI.RAM.QuarticJoined.Layout
