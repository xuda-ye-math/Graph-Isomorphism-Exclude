module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Stage

@[expose] public section

/-!
# Passing separate top and local bounds to a split table

The original top supplies the order bound and the conditional index
bound. The root letters and the second row consume only local degree.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q B : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

namespace MovingRows

structure Ready (t : Input d m s k n G Q) (F : Frame j) (c : Rules)
    (r : Tables.Rates) (p : Monomial) (a : ℕ) (B : Type) : Prop where
  width : t.width ≤ p.eval (Scales.mk d).P j.measure
  table : Focus.Support F c r p a
  entry : Focus.Support F c r (cube p) a
  top : Nat.clog 2 (Nat.card B) ≤
    F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  index : F.topLog = 0 → Nat.clog 2 (Nat.card B) ≤ (d+2+Nat.clog 2 j.measure)^c.index

theorem Fit.usable {R : Numbered d s G} (D : Fit R a B) (H : Focus.Support F c r p a)
    (ht : Nat.clog 2 (Nat.card B) ≤ F.scale * c.ambient.eval (Scales.mk d).P
      (Nat.clog 2 j.measure+1))
    (hi : F.topLog = 0 → Nat.clog 2 (Nat.card B) ≤ (d+2+Nat.clog 2 j.measure)^c.index)
    {y : Tables.Input G}
    (hm : y.measure R ≤ (Matching.packet p).eval (Scales.mk d).P j.measure) :
    Ordinary.Table.Local.Limits F c r D.split y := by
  refine ⟨?_,D.bound.trans ht,?_,fun h => D.bound.trans (hi h)⟩
  · apply le_trans _ H.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  apply le_trans _ H.degree
  rw [Nat.add_assoc]
  apply Nat.add_le_add D.small
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
  rw [Monomial.substitute_eval]
  refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
  rw [Matching.logs,Monomial.eval,pow_one]
  exact (Matching.packet p).log_substitute _ hm

end MovingRows

namespace Marked

structure Access (t : Input d m s k n G Q) (l : ℕ) (F : Frame j) (c : Rules)
    (r : Tables.Rates) (p : Monomial) (a : ℕ) (B : Type) : Prop
    extends MovingRows.Ready t F c r p a B where
  pad : k*(l+1) ≤ p.eval (Scales.mk d).P j.measure

variable (D : t.Marked l a B) (H : Access t l F c r p a B)
include H

theorem expanded : MovingRows.Ready D.mark.expanded F c r p a B :=
  ⟨D.mark.width H.width H.pad,H.table,H.entry,H.top,H.index⟩

theorem admissible (M : Fin k → Fin k → Answer G) (h : t.passes M = true) :
    Ordinary.Table.Local.Limits F c r D.fit.split (t.table M h) := by
  apply D.fit.usable H.table H.top H.index
  rw [Matching.packet_eval]
  exact (t.packet_size _ h).trans (Nat.pow_le_pow_left H.width _)

end Marked

namespace Probe

variable {i : Fin k} (D : t.Probe i a B) (H : MovingRows.Ready t F c r p a B)
include H

theorem local_width (z : G) :
    (D.problem z).width ≤ (cube p).eval (Scales.mk d).P j.measure := by
  rw [cube,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (D.width z).trans (Nat.pow_le_pow_left H.width _)

theorem local_limits [DecidableEq G] (z : G) :
    Ordinary.Table.Local.Limits F c r (D.fit z).split (D.problem z).table := by
  apply (D.fit z).usable H.entry H.top H.index
  rw [Matching.packet_eval]
  exact (D.problem z).table_size.trans (Nat.pow_le_pow_left (D.local_width H z) _)

end Probe
end GI.Faithful.Linked.Input
