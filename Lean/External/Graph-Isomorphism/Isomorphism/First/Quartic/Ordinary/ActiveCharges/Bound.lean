module

public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Output
public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Visible
public import Isomorphism.First.Quartic.Ordinary.Exit.Top

@[expose] public section

/-!
# Polynomial size of each reached visible request

The packed frame uses the root measure and the local ticket. The
additional space needed for an actual request is bounded by the
maximum reply and the running time of the layer program. Only the
two fixed exponents of these bounds enter the final estimate.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {a : Site} {m N s : ℕ} {c : Controller}

namespace ActiveCharges

def reserve (a : Site) := a.j.measure + 1 + a.y.job.measure^3950

set_option exponentiation.threshold 4096

theorem start (a : Site) : (regularVisible a.R a.y).length ≤ reserve a := by
  have h : (visiblePacket a.y.frame).length ≤ a.y.job.measure^8 :=
    Large.visible_bound a.y.frame
  rw [regularVisible,List.length_append,Codec.nat_length]
  have hm := (show 1 ≤ 16 by decide).trans a.y.job.min_measure
  exact Nat.add_le_add_left (h.trans (Nat.pow_le_pow_right hm (by decide : 8 ≤ 3950))) _

theorem replies (a : Site) (hf : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z))
    (q : a.Job) (hq : q ∈ a.path) :
    (visibleFormat.visibleOutput a.j.measure a.answer q).length ≤ reserve a :=
  (reply a hf q hq).trans (Nat.le_add_left _ _)

def coefficient (c : Controller) := 3 + c.layers.A

def exponent (c : Controller) (s : ℕ) := 1 + s*3950 + c.layers.b

theorem price (c : Controller) (root : a.j.measure ≤ N) (ticket : a.y.job.measure ≤ N^s) :
    reserve a + c.layers.fee N ≤ coefficient c * N^(exponent c s) := by
  have hn : 1 ≤ N := le_trans (by decide : 1 ≤ 16) (a.j.min_measure.trans root)
  have hp : N ≤ N^(exponent c s) := Nat.le_self_pow (by unfold exponent; omega) _
  have ht := Nat.pow_le_pow_left ticket 3950
  rw [← Nat.pow_mul] at ht
  have hv := ht.trans (Nat.pow_le_pow_right hn (show s*3950 ≤ exponent c s by
    unfold exponent
    omega))
  have hf := Nat.mul_le_mul_left c.layers.A (Nat.pow_le_pow_right hn
    (show c.layers.b ≤ exponent c s by unfold exponent; omega))
  rw [coefficient,Nat.add_mul,Routine.fee,reserve]
  omega

end ActiveCharges

open ActiveCharges

variable (layers : a.VisibleLayers m visibleFormat c N)
    (hf : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z))
    (root : a.j.measure ≤ N) (ticket : a.y.job.measure ≤ N^s)

include layers hf root ticket

theorem Site.request_bound (q : a.Job) (hq : q ∈ a.path) :
    (visibleFormat.visibleInput a.j.measure q).length ≤ coefficient c * N^(exponent c s) :=
  (Site.visible_input_length layers (start a) (replies a hf) q hq).trans (price c root ticket)

namespace ElementaryControl

variable {x : Window a} {q : x.Question}

theorem Live.body_bound (h : Live x q) {b : Elementary.Branch q.request.task x.F}
    (hb : q.request.branch = b) :
    (body a.j.measure q b).length ≤ coefficient c * N^(exponent c s) :=
  (h.visible_body_length layers (start a) (replies a hf) hb).trans (price c root ticket)

end ElementaryControl
end GI.Quartic.OrdinaryRAM.Regular
