module

public import GITheory.Group.Height.Outer.Order.Vector.Exceptional
public import GITheory.Table.Fixed.SmallSimple

@[expose] public section

/-!
# Width of the mixed vector alphabet

A nonalternating simple factor admits the same automorphism alphabet
bound as the classical families at the internal degree. In particular
the fixed coefficient 100000 leaves room for the other local data.
-/

namespace GI

universe u

variable {s : Scales} {T : Type u} [Group T]

theorem EmbedsSym.vectorPad (hd : EmbedsSym s.d T) : EmbedsSym s.vectorPad.d T := by
  obtain ⟨f,hf⟩ := hd
  let i := Fin.castLEEmb s.vectorPad_ge
  exact ⟨(Equiv.Perm.viaEmbeddingHom i).comp f,
    (Equiv.Perm.viaEmbeddingHom_injective i).comp hf⟩

theorem Gamma.vectorPad (h : Gamma s.d T) : Gamma s.vectorPad.d T :=
  ⟨h.1,fun S _ _ hs hn => (h.2 S hs hn).vectorPad⟩

namespace Simple

private theorem raise_power {a m n : ℕ} (h : a ≤ s.P ^ m) (hm : m ≤ n) :
    a ≤ s.P ^ n :=
  h.trans (Nat.pow_le_pow_right s.P_pos hm)

private theorem power_clog {a n : ℕ} (h : a ≤ s.P ^ n) :
    Nat.clog 2 a ≤ n * s.r ^ 2 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm, Nat.pow_mul]
  exact h

variable [Finite T] [IsSimpleGroup T]

theorem ClassicalFamily.vector_aut (hc : ClassicalFamily T) (hd : EmbedsSym s.d T) :
    Nat.card (MulAut T) ≤ s.P ^ 17408 := by
  obtain ⟨d⟩ := s
  rcases hc with hl|hs|hu|ho
  · exact raise_power (hl.small_aut hd) (by decide)
  · exact raise_power (hs.small_aut hd) (by decide)
  · exact hu.small_aut hd
  exact ho.small_aut hd

variable [Group.IsPerfect T]

theorem ExplicitClassification.vector_aut_of_bits (main : ExplicitClassification.{u})
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) (hb : Scales.vectorPadBits ≤ s.r) :
    Nat.card (MulAut T) ≤ s.P ^ 17408 := by
  rcases main T with h|hc|he
  · exact (ha h).elim
  · exact hc.vector_aut hd
  have hd' : s.d ≤ 2^s.r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  apply (he.vector_order hd).trans
  apply (Nat.pow_le_pow_left hd' _).trans
  rw [← Nat.pow_mul, Scales.P, ← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_left_comm, Nat.mul_comm 17408, pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)

theorem ExplicitClassification.vector_aut (main : ExplicitClassification.{u})
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ s.vectorPad.P ^ 17408 :=
  main.vector_aut_of_bits hd.vectorPad ha s.vectorPad_bits

theorem ExplicitClassification.vector_aut_clog (main : ExplicitClassification.{u})
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  power_clog (main.vector_aut hd ha)

theorem ExplicitClassification.vector_aut_log (main : ExplicitClassification.{u})
    (hd : EmbedsSym s.d T) (ha : ¬ NaturalAlternating T) :
    Nat.log 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  (Nat.log_le_clog _ _).trans (main.vector_aut_clog hd ha)

end Simple
end GI
