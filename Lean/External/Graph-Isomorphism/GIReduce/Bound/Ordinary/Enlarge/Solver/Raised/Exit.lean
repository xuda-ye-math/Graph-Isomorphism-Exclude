module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Options

@[expose] public section

/-!
# Terminal exits after top growth

A reached upper or restored job asks only for its own top.
The new packet budget is a single substitution at the original
measure. The top and index estimates use the original frame,
including the case of nonzero top after a vector attachment.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

def exitRate (a : ℕ) (p : Monomial) := (exitBits a).substitute p

def combined (a : ℕ) (p : Monomial) (e : ℕ) (r : Tables.Rates) : Rules :=
  { rates a p e r with prices :=
    ⟨⟨0,0⟩,⟨0,0⟩,(rates a p e r).prices.bits.plus (exitRate a p)⟩ }

structure Grant (a : ℕ) (p : Monomial) (e : ℕ)
    (r : Tables.Rates) (c : Rules) (j : Internal d) : Prop extends Budget a p e r c j where
  packet : (exitRate a p).eval (Scales.mk d).P j.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure

theorem grant (a : ℕ) (p : Monomial) (e : ℕ) (r : Tables.Rates) (j : Internal d) :
    Grant a p e r (combined a p e r) j := by
  have hh := Monomial.plus_eval (rates a p e r).prices.bits (exitRate a p)
    (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  refine ⟨(budget a p e r j).widen ?_,(Nat.le_add_left _ _).trans hh⟩
  exact ⟨(Nat.le_add_right _ _).trans hh,le_rfl,le_rfl,le_rfl⟩

theorem Grant.widen {C : Rules} (U : Grant a p e r c j) (hc : RulesWithin j c C) :
    Grant a p e r C j := ⟨U.toBudget.widen hc,U.packet.trans hc.bits⟩

variable (h : R.Raised F p e) (U : Grant a p e r c j)

include h U

theorem order_ambient :
    F.topLog ≤ R.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  have ht : F.topLog ≤ F.scale := by unfold Frame.scale; omega
  have hr := (reserve a).pos (Scales.mk d).P_pos (Nat.succ_pos (Nat.clog 2 u.measure))
  exact ht.trans ((Nat.le_mul_of_pos_right _ hr).trans
    ((h.transfer (reserve a)).trans (Nat.mul_le_mul_left _ U.room)))

variable {v : Internal d} (G : Frame v) (hd : 5 ≤ d)
    (ht : G.topLog ≤ F.topLog)
    (hb : v.measure ≤ (ticketMeasure a).eval (Scales.mk d).P u.measure)

include ht hb in
theorem allowed (hn : G.Reached hd) : R.Allowed c (G.question hd).pureTop := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (G.question_bits hd).trans
    apply le_trans _ U.packet
    rw [exitRate,exitBits,Monomial.substitute_eval,Monomial.substitute_eval]
    exact packetPrice.mono_size _ (hb.trans ((ticketMeasure a).mono_size _ h.measure))
  · rw [G.top_eq hd hn]
    exact ht.trans (h.order_ambient U)
  · exact Nat.mul_pos (Nat.succ_pos _) (c.base.pos (Scales.mk d).P_pos (Nat.succ_pos _))
  intro hz
  rw [G.index_eq hd,G.top_eq hd hn]
  exact ht.trans ((h.initial hz).trans (Nat.pow_le_pow_right
    ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min _ _)) U.index))

end Raised

end GI.Faithful.Ordinary.Frame
