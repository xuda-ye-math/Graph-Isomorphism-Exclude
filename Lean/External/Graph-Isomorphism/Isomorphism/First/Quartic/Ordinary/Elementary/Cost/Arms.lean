module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Compile
public import Isomorphism.First.Quartic.Ordinary.Elementary.Services
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes

@[expose] public section

/-!
# Uniform routines for the three kinds of active questions

The compiler chooses each routine before any installation, degree
or invocation. On a selected occurrence its semantic obligations
are exactly the corresponding field of `Underlying`.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

variable (a : Site) (m : ℕ) (c : Controller) (N : ℕ) (r : Routine)

def ExternalAt : Prop :=
  ∀ (x : Window a) (q : x.Question), Live x q →
    ∀ t, q.request.branch = .top t →
      let Q := x.top.run q t
      ConfinedRun a.visible a.f m a.d r (topWord a.j.measure q t)
        (Jobs.response (q.request.task.top x.F).range.subtype (Q.run a.f))
        (Q.requests a.f) (c.layers.fee N) N

def PrincipalAt : Prop :=
  ∀ (x : Window a) (q : x.Question) (h : Live x q)
      (ha : ¬ q.request.task.topOnly x.F) v hv, q.request.branch = .active (.linear v hv) ha →
    Executes a a.visible m c N r (activeWord a.j.measure q (.linear v hv))
      (Jobs.vectorReply q.request.task.leaf.frame) (observe a (x.principal q ha h v hv))

def OrbitAt : Prop :=
  ∀ (x : Window a) (q : x.Question) (h : Live x q)
      (ha : ¬ q.request.task.topOnly x.F) w hn, q.request.branch = .active (.perfect w hn) ha →
    Executes a a.visible m c N r (activeWord a.j.measure q (.perfect w hn))
      (Jobs.vectorReply q.request.task.leaf.frame) (observe a (x.orbit q ha h w hn))

namespace Cost

open Regular.Comparison

structure Charge (a : Site) (t₀ : Raised.Plan) (layer : Routine) (N : ℕ) : Prop where
  count : events a ≤ capacity t₀ N
  input : Initial.incoming a.t layer N ≤ Initial.incoming t₀ layer N
  reply : allowance a.t N ≤ allowance t₀ N
  domain : OrbitSolver.domain a.t = OrbitSolver.domain t₀

theorem pay_to {a : Site} {t₀ : Raised.Plan} {layer : Routine} {N : ℕ}
    (h : Resources a layer N) (bill : Charge a t₀ layer N)
    (input answer : Bits) (log : Layers.Script)
    (hi : input.length ≤ Initial.incoming a.t layer N)
    (hl : log.length ≤ events a)
    (hr : ∀ z ∈ log, z.2.length ≤ allowance a.t N) :
    (source a input answer log).wideSize + layer.fee N ≤ price t₀ layer N := by
  have ht := Initial.tape_length log Prod.fst Prod.snd _ (fun z hz => (hr z hz).trans bill.reply)
  have he : log.map (fun z => (z.1,z.2)) = log := List.map_id log
  rw [he] at ht
  have hlog := hl.trans bill.count
  have base := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h.cap.degree 2)
    h.cap.scale) h.cap.work
  have before := Nat.add_le_add (Nat.add_le_add base (hi.trans bill.input)) hlog
  exact Nat.add_le_add_right
    (Nat.add_le_add before (ht.trans (Nat.mul_le_mul_right _ hlog))) _

end Cost

def Provides (t₀ : Raised.Plan) {ρ : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d)
    (layer : Routine) (m : ℕ) (arm : Site → ℕ → Controller → ℕ → Routine → Prop) : Prop :=
  ∃ r : Routine, ∀ {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) {c : Controller} {N : ℕ},
    (a.site y).t.rates = ρ → HEq (a.site y).S.tables (T d hd) → c.layers = layer →
      Cost.Resources (a.site y) layer N → Cost.Charge (a.site y) t₀ layer N →
        arm (a.site y) m c N r

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
