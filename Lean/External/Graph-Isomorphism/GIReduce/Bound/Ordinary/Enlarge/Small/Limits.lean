module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Problem
public import GIReduce.Bound.Ordinary.Table.Local.Matching

@[expose] public section

/-!
# Price and size support with all actions in the local factor

The split has trivial first image. The second image and the
table auxiliary action fit in one local allowance. The packet
bound agrees with the original projection bound.
-/

namespace GI.Faithful.Linked.Input.Focus

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} {t : Input d m s k n G Q}
    (D : t.Focus a)

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

structure Support (F : Frame j) (c : Rules) (r : Tables.Rates) (p : Monomial) (a : ℕ) : Prop where
  bits : (Matching.bits r p).eval (Scales.mk d).P j.measure ≤
    c.prices.bits.eval (Scales.mk d).P j.measure
  degree : 4*a + (Matching.base r p).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    (F.maxLog+1) * c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)

theorem Support.usable (H : Support F c r p a)
    {R : Numbered d s G} {S : Split R} {y : Tables.Input G}
    (hs : S.t ≤ 4*a) (hz : Nat.clog 2 (Nat.card S.top.range) = 0)
    (hm : y.measure R ≤ (Matching.packet p).eval (Scales.mk d).P j.measure) :
    Ordinary.Table.Local.Limits F c r S y := by
  refine ⟨?_,hz.le.trans (Nat.zero_le _),?_,fun _ => hz.le.trans (Nat.zero_le _)⟩
  · apply le_trans _ H.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  apply le_trans _ H.degree
  rw [Nat.add_assoc]
  apply Nat.add_le_add hs
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
  rw [Monomial.substitute_eval]
  refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
  rw [Matching.logs,Monomial.eval,pow_one]
  exact (Matching.packet p).log_substitute _ hm

structure Ready (t : Input d m s k n G Q) (F : Frame j) (c : Rules)
    (r : Tables.Rates) (p : Monomial) (a : ℕ) : Prop where
  width : t.width ≤ p.eval (Scales.mk d).P j.measure
  table : Support F c r p a
  entry : Support F c r (cube p) a

variable (H : Ready t F c r p a)
include H

theorem admissible (M : Fin k → Fin k → Answer G) (h : t.passes M = true) :
    Ordinary.Table.Local.Limits F c r D.split (t.table M h) := by
  apply H.table.usable D.small D.zero
  rw [Matching.packet_eval]
  exact (t.packet_size _ h).trans (Nat.pow_le_pow_left H.width _)

theorem local_width (i : Fin k) (z : G) :
    (D.problem i z).width ≤ (cube p).eval (Scales.mk d).P j.measure := by
  rw [cube,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (D.width i z).trans (Nat.pow_le_pow_left H.width _)

theorem local_limits [DecidableEq G] (i : Fin k) (z : G) :
    Ordinary.Table.Local.Limits F c r (D.entrySplit i z) (D.problem i z).table := by
  apply H.entry.usable (D.entry_size i z) (D.entry_log i z)
  rw [Matching.packet_eval]
  exact (D.problem i z).table_size.trans (Nat.pow_le_pow_left (D.local_width H i z) _)

end GI.Faithful.Linked.Input.Focus
