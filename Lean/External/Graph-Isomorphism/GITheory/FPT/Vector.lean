module

public import GITheory.FPT.Outer

@[expose] public section

/-!
# The mixed vector bound at every input degree

The recursion already uses an internal scale. Taking its seed above all
sporadic orders preserves the vector coefficient. The input degree itself
has no lower bound involving the catalog.
-/

namespace GI.CFSG

variable {s : Scales} {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem Factors.vector_aut_all (main : Factors) (hd : EmbedsSym s.d T) (ha : ¬ Simple.NaturalAlternating T) :
    Nat.card (MulAut T) ≤ s.vectorPad.P ^ 17408 :=
  main.vector_aut_of_bits s.vectorPad_orders hd.vectorPad ha s.vectorPad_bits

private theorem power_clog {a n : ℕ} (h : a ≤ s.P ^ n) :
    Nat.clog 2 a ≤ n * s.r ^ 2 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm, Nat.pow_mul]
  exact h

theorem Factors.vector_aut_clog_all (main : Factors) (hd : EmbedsSym s.d T)
    (ha : ¬ Simple.NaturalAlternating T) :
    Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  power_clog (main.vector_aut_all hd ha)

/-! ## Specialization to the classification in local models -/

theorem vector_aut_all (main : CFSG) (hd : EmbedsSym s.d T) (ha : ¬ Simple.NaturalAlternating T) :
    Nat.card (MulAut T) ≤ s.vectorPad.P ^ 17408 :=
  main.factors.vector_aut_all hd ha

theorem vector_aut_clog_all (main : CFSG) (hd : EmbedsSym s.d T)
    (ha : ¬ Simple.NaturalAlternating T) :
    Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  main.factors.vector_aut_clog_all hd ha

end GI.CFSG
