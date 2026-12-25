module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Close

@[expose] public section

/-!
# Fixed rates for the mixed action

The price table is independent of the root and of its parameter.
The local bound for an unresolved piece is expressed in the original
measure. All current frames use one common packet bound. No per-edge
substitution is iterated along a recursive path.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tasks GI.Faithful.Inflated

variable {d a k b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {C c q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    {v w : Monomial}

structure Tariff where
  a : ℕ
  r : Tables.Rates
  b : ℕ
  fee : Monomial
  equations : Rules
  equationWork : Monomial
  equationCalls : Monomial
  other : Rules
  domain : Monomial

namespace Tariff

variable (t : Tariff)

def primary := Stage.dispatchRules t.a t.r ⟨0,0⟩ ⟨0,0⟩ 0

def shared := simultaneous t.primary t.equations

def joint := (t.shared.atRoot t.domain).pool t.other

def routeWork := Bridge.activeWork t.b t.a t.r t.fee (t.equationWork.substitute copySize)

def routeCalls := Bridge.activeCalls t.a t.r (t.equationCalls.substitute copySize)

def addRate (p y z : Monomial) :=
  (y.substitute p).plus (((Monomial.mk 0 5).substitute p).product z)

def rules : Rules := { t.joint with prices :=
  ⟨addRate t.domain.asWork t.routeWork t.other.prices.work,
    addRate t.domain t.routeCalls t.other.prices.calls,t.joint.prices.bits⟩ }

theorem shared_within (j : Internal d) :
    RulesWithin j (t.shared.atRoot t.domain) t.rules :=
  let h := RulesWithin.left j (t.shared.atRoot t.domain) t.other
  ⟨h.bits,h.ambient,h.base,h.index⟩

theorem other_within (j : Internal d) : RulesWithin j t.other t.rules :=
  let h := RulesWithin.right j (t.shared.atRoot t.domain) t.other
  ⟨h.bits,h.ambient,h.base,h.index⟩

theorem bridge (h : R.Scope F t.domain) : R.Bridge F t.rules t.shared :=
  fun z => (t.shared_within j).allowed (h.allowed t.shared z.property)

theorem price (F : Frame u) {N T : ℕ} (hT : 0 < T) (hN : 2 ≤ N)
    (p y z : Monomial) (hm : u.measure ≤ p.eval T N) :
    y.eval T u.measure + (7+6*F.taskMass)*2 * z.eval T N ≤ (addRate p y z).eval T N := by
  have h2 := (by decide : 2 ≤ 16).trans u.min_measure
  have hl : (7+6*F.taskMass)*2 ≤ u.measure^5 :=
    (Nat.mul_le_mul (Router.length F) h2).trans_eq (pow_succ u.measure 4).symm
  apply le_trans _ (Monomial.plus_eval _ _ hT hN)
  rw [Monomial.substitute_eval,Monomial.product_eval,Monomial.substitute_eval]
  apply Nat.add_le_add (y.mono_size T hm)
  apply Nat.mul_le_mul_right
  simpa only [Monomial.eval,pow_zero,one_mul] using hl.trans (Nat.pow_le_pow_left hm 5)

theorem work (hd : 5 ≤ d) (hm : u.measure ≤ t.domain.eval (Scales.mk d).P j.measure) :
    t.routeWork.eval (Scales.mk d).F u.measure +
      (7+6*F.taskMass)*2 * t.other.prices.work.eval (Scales.mk d).F j.measure ≤
    t.rules.prices.work.eval (Scales.mk d).F j.measure :=
  price F (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure) _ _ _
    (hm.trans (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))

theorem calls (hm : u.measure ≤ t.domain.eval (Scales.mk d).P j.measure) :
    t.routeCalls.eval (Scales.mk d).P u.measure +
      (7+6*F.taskMass)*2 * t.other.prices.calls.eval (Scales.mk d).P j.measure ≤
    t.rules.prices.calls.eval (Scales.mk d).P j.measure :=
  price F (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure) _ _ _ hm

end Tariff

end GI.Faithful.Ordinary.Frame
