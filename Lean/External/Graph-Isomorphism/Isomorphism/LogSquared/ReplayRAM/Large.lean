module

public import Isomorphism.LogSquared.ReplayRAM.ShortExit
public import Isomorphism.LogSquared.ReplayRAM.Stable

@[expose] public section

/-! # Compare every reached proposal with the common answer function -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

variable (v : Visit)

def Active := A.radius v.d < v.j.degree

theorem Active.large {A : Source} {v : Visit} (h : A.Active v) : v.d < v.j.degree :=
  (A.covers v.d).trans_lt h

theorem Active.size {A : Source} {v : Visit} (h : A.Active v) : 1 < v.j.degree :=
  lt_trans (by have := v.hd; omega) h.large

abbrev Offer := Quartic.Proposal A.p v.j

def response (y : A.Offer v) := A.fixed.answers v.d v.hd y.val

variable (h : A.Active v)

def plan (h : A.Active v) := (A.expand v.d v.hd).expand v.j h.size h.large

def offers (h : A.Active v) := (A.plan v h).requests (A.response v)

theorem short (y : A.Offer v) (mem : y ∈ A.offers v h)
    (no : ¬ y.val.degree^4 ≤ v.j.degree^3) :
    y.val.degree ≤ A.radius v.d :=
  (A.prices v.d v.hd).short (by have := v.hd; omega) h.large (A.response v) y mem no

theorem agreement (h : A.Active v) :
    let g := Query.induced (handle A.base v.j h.size) (A.fixed.replies v)
    (A.plan v h).run (A.response v) = (A.plan v h).run g ∧
    A.offers v h = (A.plan v h).requests g := by
  refine stable (f := A.response v) _ ?_
  intro y hy
  unfold Query.induced handle
  split
  · rfl
  · rename_i large
    exact A.short_answer v.hd y.val (A.short v h y hy large)

end Source

end GI.LogSquared.Replay
end
