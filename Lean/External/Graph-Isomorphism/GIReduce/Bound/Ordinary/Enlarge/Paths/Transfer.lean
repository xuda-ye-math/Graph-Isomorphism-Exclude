module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Paths.Global
public import GIReduce.Bound.Pass.Requests

@[expose] public section

/-!
# Charging descendant requests in one scope

Only one polynomial substitution is made, at the initial frame.
For the trivial-top pass the index is polynomial in d plus log of
the original packet, not in the request scale P.
-/

namespace GI.Faithful.Ordinary

open GI.Bound

namespace Rules

def logDomain (p : Monomial) : Monomial := ⟨p.param + p.size + 1,1⟩

def indexPower (p : Monomial) : ℕ := Nat.clog 2 (p.param + p.size + 1) + 2

def atRoot (c : Rules) (p : Monomial) : Rules where
  prices := ⟨c.prices.work.substitute p.asWork,c.prices.calls.substitute p,c.prices.bits.substitute p⟩
  ambient := c.ambient.substitute (logDomain p)
  base := c.base.substitute (logDomain p)
  index := indexPower p * c.index

variable {d N M : ℕ} {p : Monomial} (h : M ≤ p.eval (Scales.mk d).P N)
include h

theorem root_log (q : Monomial) :
    q.eval (Scales.mk d).P (Nat.clog 2 M + 1) ≤
      (q.substitute (logDomain p)).eval (Scales.mk d).P (Nat.clog 2 N + 1) := by
  rw [Monomial.substitute_eval]
  apply q.mono_size
  simpa only [logDomain,Monomial.eval,pow_one] using p.log_substitute _ h

theorem root_parameter :
    CurrentTop.parameter d M ≤ CurrentTop.parameter d N ^ indexPower p := by
  let D := CurrentTop.parameter d N
  have hD : d + 2 ≤ D^2 := (Nat.le_add_right _ _).trans (Nat.le_self_pow (by decide) D)
  have hc : p.param + p.size + 1 ≤ D ^ Nat.clog 2 (p.param + p.size + 1) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_left (CurrentTop.parameter_min _ _) _)
  rw [indexPower,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ hc)
  rw [Nat.succ_mul,add_comm]
  exact Nat.add_le_add hD (CurrentTop.log_domain h)

end Rules

namespace Frame

variable {d a : ℕ} {j u : Internal d} (F : Frame j) (H : Frame u)

/-- Data needed to promote a full short wreath request without altering it. -/
structure Scope (p : Monomial) : Prop where
  measure : u.measure ≤ p.eval (Scales.mk d).P j.measure
  top : H.topLog ≤ F.topLog
  localOrder : H.maxLog ≤ F.maxLog

variable {F H} {p : Monomial} {n : ℕ}

theorem OrdinaryPath.scope (h : F.OrdinaryPath a H n)
    (main : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    F.Scope H (packetPower a) :=
  ⟨h.full_measure main estimates,h.limits.2.1,h.limits.2.2⟩

namespace Scope

variable (s : F.Scope H p) (c : Rules)

include s

theorem scale : H.scale ≤ F.scale :=
  Nat.add_le_add_right (Nat.add_le_add s.top s.localOrder) _

theorem allowed {z : Short d} (h : H.Allowed c z) : F.Allowed (c.atRoot p) z where
  bits := by
    apply h.bits.trans
    rw [Rules.atRoot,Monomial.substitute_eval]
    exact c.prices.bits.mono_size _ s.measure
  top := h.top.trans (Nat.mul_le_mul s.scale (Rules.root_log s.measure _))
  degree := h.degree.trans (Nat.mul_le_mul (Nat.add_le_add_right s.localOrder _)
    (Rules.root_log s.measure _))
  index h0 := by
    have he := Nat.eq_zero_of_le_zero (s.top.trans_eq h0)
    apply (h.index he).trans
    rw [Rules.atRoot,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Rules.root_parameter s.measure) _

def rename (z : H.Request c) : F.Request (c.atRoot p) := ⟨z.val,s.allowed c z.property⟩

end Scope

end Frame

end GI.Faithful.Ordinary
