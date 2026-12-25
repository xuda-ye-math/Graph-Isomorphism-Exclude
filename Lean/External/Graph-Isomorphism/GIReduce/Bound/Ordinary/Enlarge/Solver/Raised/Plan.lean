module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Action

@[expose] public section

/-!
# Fixed original-size rates in the raised-top model

All projected comparisons and terminal exits share a single
root budget. The other rate covers the late and active pieces,
the top-only elementary service, and the local auxiliary steps.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage


structure Plan where
  a : ℕ
  rates : Tables.Rates
  b : ℕ
  fee : Monomial
  domain : Monomial
  depth : ℕ
  other : Rules

namespace Plan

variable (t : Plan)

def shared := (combined t.a t.domain t.depth t.rates).pool t.other

def singleWork := t.other.prices.work.plus
  (((rowsWork t.a t.rates).substitute t.domain.asWork).plus
    (comparisonWork t.a t.domain t.rates))

def singleCalls := t.other.prices.calls.plus
  ((comparisonCalls t.a t.domain t.rates).plus ⟨0,1⟩)

def totalWork :=
  ((Router.work t.b t.a t.rates t.fee).substitute t.domain.asWork).plus
    (((Monomial.mk 0 4).substitute t.domain.asWork).product t.singleWork)

def totalCalls := ((Monomial.mk 0 4).substitute t.domain).product t.singleCalls

def rules : Rules := { t.shared with prices :=
  ⟨t.totalWork,t.totalCalls,t.shared.prices.bits⟩ }

theorem other_within (j : Internal d) : RulesWithin j t.other t.rules :=
  let h := RulesWithin.right j (combined t.a t.domain t.depth t.rates) t.other
  ⟨h.bits,h.ambient,h.base,h.index⟩

theorem grant (j : Internal d) : Grant t.a t.domain t.depth t.rates t.rules j :=
  let h := RulesWithin.left j (combined t.a t.domain t.depth t.rates) t.other
  (Raised.grant t.a t.domain t.depth t.rates j).widen ⟨h.bits,h.ambient,h.base,h.index⟩

theorem single_work (j u : Internal d) (hm : u.measure ≤ t.domain.asWork.eval (Scales.mk d).F j.measure) :
    oneWork j u t.a t.rates t.domain (t.other.prices.work.eval (Scales.mk d).F j.measure) ≤
      t.singleWork.eval (Scales.mk d).F j.measure := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := (Scales.mk d).F_pos
  have hs := local_work t.a t.rates u
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply Nat.add_le_add_left
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  rw [Monomial.substitute_eval]
  apply le_trans _ (Nat.add_le_add_right ((rowsWork t.a t.rates).mono_size _ hm) _)
  omega

theorem single_calls (j : Internal d) :
    oneCalls j t.a t.rates t.domain (t.other.prices.calls.eval (Scales.mk d).P j.measure) ≤
      t.singleCalls.eval (Scales.mk d).P j.measure := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hp := (Scales.mk d).P_pos
  apply le_trans _ (Monomial.plus_eval _ _ hp h2)
  apply Nat.add_le_add_left
  apply le_trans _ (Monomial.plus_eval _ _ hp h2)
  exact Nat.add_le_add_left (by simpa [Monomial.eval] using h2) _

end Plan

end Raised

end GI.Faithful.Ordinary.Frame
