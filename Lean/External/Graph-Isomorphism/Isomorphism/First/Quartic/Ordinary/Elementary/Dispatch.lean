module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Services

@[expose] public section

/-!
# Installing the active arm for both ordinary presentations

Only one body is selected per occurrence. The same physical routine is
used on the direct and copied frames. The proof identifies the exact
observable traces of that occurrence before applying the uniform
controller bound.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

variable {a : Site} {W : Channel a} {m N : ℕ} {c : Controller} {C : Engine}
    (S : Underlying a W m c N C) (x : Window a) (q : x.Question) (h : Live x q)

include S h in
theorem Underlying.selected (b : Elementary.Branch q.request.task x.F) (hb : q.request.branch = b) :
    Executes a W m c N (C.cases.select (mode q b)) (body a.j.measure q b)
      (Jobs.affineBranch a.j.measure q.request.task x.F b).reply (x.result q b) := by
  cases b with
  | top t =>
    rw [x.top_eq]
    exact (S.top x q h t hb).execute a.P a.node
  | active s ha =>
    cases s with
    | linear v hv =>
      rw [x.linear_eq q ha h v hv]
      exact S.linear x q h ha v hv hb
    | perfect w hn =>
      rw [x.perfect_eq q ha h w hn]
      exact S.perfect x q h ha w hn hb

include S h in
theorem Underlying.performs (hN : 1 ≤ N) (hc : c.arm .active = C.routine) :
    Run W a.P a.f a.node m a.d (c.arm .active).code (Jobs.affinePacket a.j.measure q).input
      ((Jobs.affinePacket a.j.measure q).reply ((x.fragment q).body.run a.f))
      ((x.fragment q).visits a.f) ((x.fragment q).body.requests a.f)
      (c.layers.fee N) ((c.arm .active).fee N) := by
  rw [hc,input]
  exact C.cases.dispatch (mode q q.request.branch) hN (S.selected x q h _ rfl)

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
