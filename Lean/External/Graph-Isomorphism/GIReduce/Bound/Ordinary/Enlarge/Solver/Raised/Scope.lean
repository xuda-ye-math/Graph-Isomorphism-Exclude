module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Assembly.Schedule
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Options

@[expose] public section

/-!
# Scope after a primitive top extension

A current top can be larger than the original one. The additive
term is polynomial in d plus the binary logarithm of the original
measure. This term remains visible independently of the ambient
budget, in particular for an initially trivial top.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

structure Raised (R : Frame j) (F : Frame u) (p : Monomial) (e : ℕ) : Prop where
  measure : u.measure ≤ p.eval (Scales.mk d).P j.measure
  localOrder : F.maxLog ≤ R.maxLog
  order : F.topLog ≤ R.topLog + CurrentTop.parameter d j.measure ^ e

namespace Raised

def increase (e : ℕ) := (Monomial.mk 0 0).plus ⟨e,e⟩

def ambient (p q : Monomial) (e : ℕ) :=
  (increase e).product (q.substitute (Rules.logDomain p))

theorem parameter (d N : ℕ) :
    CurrentTop.parameter d N ≤ (Scales.mk d).P * (Nat.clog 2 N + 1) := by
  rw [CurrentTop.parameter,Nat.mul_succ,Nat.add_comm]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Scales.mk d).P_pos)
    (Scales.mk d).degree_le_P

theorem increase_eval (j : Internal d) (e : ℕ) :
    1 + CurrentTop.parameter d j.measure ^ e ≤
      (increase e).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
  rw [Monomial.eval,Monomial.eval,pow_zero,pow_zero,one_mul,← mul_pow]
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (parameter _ _) _) _

variable (h : R.Raised F p e)

include h

theorem initial (hz : R.topLog = 0) :
    F.topLog ≤ CurrentTop.parameter d j.measure ^ e := by
  simpa only [hz,zero_add] using h.order

theorem scale :
    F.scale ≤ R.scale * (increase e).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (increase_eval j e))
  rw [Nat.mul_add,Nat.mul_one]
  have hs : 0 < R.scale := Nat.succ_pos _
  have hm := Nat.le_mul_of_pos_left (CurrentTop.parameter d j.measure ^ e) hs
  have ht := h.order
  have hl := h.localOrder
  unfold Frame.scale at *
  omega

theorem transfer (q : Monomial) :
    F.scale * q.eval (Scales.mk d).P (Nat.clog 2 u.measure + 1) ≤
      R.scale * (ambient p q e).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  rw [ambient,Monomial.product_eval,← Nat.mul_assoc]
  exact Nat.mul_le_mul h.scale (Rules.root_log h.measure _)

theorem after {v : Internal d} {G : Frame v} {q : Monomial} (s : F.Scope G q) :
    R.Raised G (q.substitute p) e where
  measure := by
    rw [Monomial.substitute_eval]
    exact s.measure.trans (q.mono_size _ h.measure)
  localOrder := s.localOrder.trans h.localOrder
  order := s.top.trans h.order

end Raised

theorem Scope.raised (h : R.Scope F p) (e : ℕ) : R.Raised F p e :=
  ⟨h.measure,h.localOrder,h.top.trans (Nat.le_add_right _ _)⟩

end GI.Faithful.Ordinary.Frame
