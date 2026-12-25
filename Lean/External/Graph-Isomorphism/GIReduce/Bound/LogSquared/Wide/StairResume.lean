module

public import GIReduce.Bound.LogSquared.Wide.StairHard

@[expose] public section

/-!
# Installing the scan behind the orbit test
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Stair
open GI.Faithful GI.Bound GI.Faithful.Ordinary GI.Faithful.Layer
variable {d w p e : ℕ} {j : Internal d} {c : Rules} (F : Frame j) (hd : 5 ≤ d)

structure Continuation (c : Rules) (w : ℕ) (hd : 5 ≤ d) where
  expand (j : Internal d) (F : Frame j) : F.Exact → Hard F hd c →
    Query (fun y : Packet F c w => y.val.Reply) j.Reply

namespace Continuation
variable {hd : 5 ≤ d} (U : Continuation c w hd) (hc : c.prices.bits = Origin.bits w p)
    (hp : packetExponent ≤ (p+2)*42) (e : ℕ)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) he hr (f : ∀ y : Packet F c w, y.val.Reply),
    (∀ y ∈ (U.expand j F he hr).requests f, y.val.Good (f y)) →
      j.Good ((U.expand j F he hr).run f)

def Priced (a b m u : ℕ) : Prop :=
  ∀ (j : Internal d), j.Compact → ∀ (F : Frame j) he hr (f : ∀ y : Packet F c w, y.val.Reply),
    let Q := U.expand j F he hr
    Q.localCost f ≤ LogSquaredBudget a b j.measure d ∧
    (Q.requests f).length ≤ (d+2+j.degree)^m ∧
    ∀ y ∈ Q.requests f, d+2+y.val.sourceDegree ≤ (d+2+j.degree)^u

def compile : Origin.Continuation c w hd where
  expand j F he hr :=
    if h : Fits F hd c then query F hd hc hp h e
    else .charge (fee F hd e 0) (U.expand j F he ⟨hr,h⟩)

theorem correct (hu : U.Correct) : (U.compile hc hp e).Correct := by
  intro j F he hr f
  unfold compile
  dsimp only
  split
  · exact Stair.correct F hd hc hp _ e f
  exact hu j F he _ f

variable {a b m u : ℕ}

theorem priced (hu : U.Priced a b m u) :
    (U.compile hc hp e).Priced (e+a) (price e+b+1) m (max exponent u) := by
  intro j hj F he hr f
  dsimp only [compile]
  split
  · rename_i h
    obtain ⟨hw,hr,hs⟩ := Stair.priced F hd hc hp h e f hj
    refine ⟨?_,hr.trans (Nat.one_le_pow _ _ (by omega)),?_⟩
    · exact (Nat.le_add_right _ 0).trans (LogSquaredBudget.sum hw (Nat.zero_le _))
    exact fun y hy => (hs y hy).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  rename_i hx
  obtain ⟨hw,hr,hs⟩ := hu j hj F he ⟨hr,hx⟩ f
  refine ⟨LogSquaredBudget.sum (bound F hd e (Nat.zero_le _)) hw,hr,?_⟩
  exact fun y hy => (hs y hy).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end Continuation
end GI.LogSquared.Wide.Stair
