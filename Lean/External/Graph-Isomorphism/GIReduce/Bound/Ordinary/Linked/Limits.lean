module

public import GIReduce.Bound.Ordinary.Linked.Price
public import GIReduce.Bound.Ordinary.Matching.Limits

@[expose] public section

/-!
# Placing the top table inside an ordinary frame

The projection need only be faithful on its image. The same
packet bound works for every possible matrix of raw replies.
The table rate controls both query size and local work.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

structure Limits (F : Frame j) (c : Rules) (r : Tables.Rates) (p : Monomial) : Prop where
  support : Matching.Support c r p j
  width : t.width ≤ p.eval (Scales.mk d).P j.measure
  top : Nat.clog 2 (Nat.card Q) ≤
    F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  index : F.topLog = 0 → Nat.clog 2 (Nat.card Q) ≤ (d+2+Nat.clog 2 j.measure)^c.index

theorem table_limits (H : t.Limits F c r p)
    (M : Fin k → Fin k → Answer G) (h : t.passes M = true) :
    Ordinary.Table.Limits F c r t.numbered (t.table M h) := by
  have hm : (t.table M h).measure t.numbered ≤ (Matching.packet p).eval (Scales.mk d).P j.measure := by
    rw [Matching.packet_eval]
    exact (t.packet_size M h).trans (Nat.pow_le_pow_left H.width _)
  refine ⟨?_,H.top,?_,H.index⟩
  · apply le_trans _ H.support.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos F.maxLog))
    apply le_trans _ H.support.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet p).log_substitute _ hm

def fee (e : ℕ) :=
  k^4 * (s^2+1)^3 * t.width^e + t.width^(16+e) + (t.width^9)^(6+e)

private theorem exponent_bound (e : ℕ) :
    max (max (13+e) (16+e)+1) (9*(6+e)) + 1 ≤ Matching.Problem.exponent e := by
  unfold Matching.Problem.exponent
  omega

theorem fee_bound (e : ℕ) : t.fee e ≤ t.width^(Matching.Problem.exponent e) := by
  apply le_trans _ (Nat.pow_le_pow_right t.positive (exponent_bound e))
  exact Tables.Size.plus t.minWidth
    (Tables.Size.plus t.minWidth (Tables.Size.mul t.trials (le_refl _)) (le_refl _))
    (pow_mul _ _ _).symm.le

end GI.Faithful.Linked.Input
