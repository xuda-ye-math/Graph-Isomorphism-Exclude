module

public import GITheory.Group.Classification.Explicit
public import GITheory.Table.Fixed.SmallSimple
public import GITheory.Group.Height.Price

@[expose] public section

/-!
# Minimal action size from the explicit classification

The exceptional families only use their group orders. For the
classical alternatives the available automorphism bound suffices,
since the inner group is an isomorphic copy of the simple group.
-/

namespace GI.Height

open GI.Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {d : ℕ}

private theorem weaken {a b z : ℕ} (h : z ≤ (Scales.mk d).P ^ a) (ha : a ≤ b) :
    z ≤ (Scales.mk d).P ^ b := by
  have hp : 0 < (Scales.mk d).P := by unfold Scales.P; positivity
  exact h.trans (Nat.pow_le_pow_right hp ha)

theorem classical_order (hd : EmbedsSym d T) (h : ClassicalFamily T) :
    Nat.card T ≤ (Scales.mk d).P ^ 17408 := by
  have hi : Nat.card T ≤ Nat.card (MulAut T) :=
    Nat.card_le_card_of_injective MulAut.conj conj_injective
  rcases h with hl|hs|hu|ho
  · exact weaken (hl.small hd) (by decide)
  · exact hi.trans (weaken (hs.small_aut hd) (by decide))
  · exact hi.trans (hu.small_aut hd)
  · exact hi.trans (ho.small_aut hd)

theorem size_bound (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T)
    (h : SizeCase T (248^2)) : Nat.card T ≤ (Scales.mk d).P ^ (512^2) := by
  rcases h with ⟨m,hm,⟨e⟩⟩|hc|hb
  · have he := letters_eq (by omega : 5 ≤ m) e
    exact (ho (by omega)).elim
  · exact weaken (classical_order hd hc) (by decide)
  have hu := (Nat.le_add_right d 2).trans (Scales.mk d).degree_le_P
  exact weaken ((hb.order hd).trans (Nat.pow_le_pow_left hu _)) (by decide)

theorem classified_volume (main : ExplicitClassification.{0}) (hd : EmbedsSym d T)
    (ho : ¬ 5 ≤ letters T) :
    volume T ≤ 512^2 * (Scales.mk d).r^2 := by
  have hu := size_bound hd ho (main.sizeCase T)
  rw [Scales.P,← pow_mul,mul_comm] at hu
  exact (volume.le_log T).trans ((Nat.log_mono_right hu).trans
    (Nat.log_pow (by decide : 1 < 2) _).le)

end GI.Height


