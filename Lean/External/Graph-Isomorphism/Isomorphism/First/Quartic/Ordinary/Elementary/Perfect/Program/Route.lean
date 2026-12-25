module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Channel

@[expose] public section

/-!
# Exact requests and replies of the submitted dialogue

Only the marked preliminary call changes the channel. Ordinary
answers are read without translation. Recovering the chart response
uses the result cast carried by its actual branch port.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary.Task GI.Tasks

section

open GI.Bound

variable {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {G A B : Type} (v : R.ShortProgram c A)
    (w : A → Query (fun r : GI.Abelian.Preliminary.Request G => r.Reply) B)
    (cost : ℕ) (f : ∀ z : OrbitTicket R c G, z.Reply)

private def stage : Query (OrbitTicket.Reply (F := R) (c := c) (G := G)) B :=
  .charge cost <|
    (Query.reindex (Reply := OrbitTicket.Reply) OrbitTicket.ordinary v).bind fun a =>
      Query.reindex (Reply := OrbitTicket.Reply) OrbitTicket.preliminary (w a)

private theorem trace_stage : (stage v w cost).requests f =
    (v.requests (fun z => f (.ordinary z))).map OrbitTicket.ordinary ++
      ((w (v.run (fun z => f (.ordinary z)))).requests
        (fun z => f (.preliminary z))).map OrbitTicket.preliminary := by
  rw [stage,Query.requests,Query.requests_bind,Query.reindex_requests,Query.reindex_run,
    Query.reindex_requests]

private theorem run_stage : (stage v w cost).run f =
    (w (v.run (fun z => f (.ordinary z)))).run (fun z => f (.preliminary z)) := by
  rw [stage,Query.run,Query.run_bind,Query.reindex_run,Query.reindex_run]

end

namespace Source

variable (u : Source)

set_option maxHeartbeats 800000 in
theorem path_eq :
    u.path = (u.raised.requests u.s.a.f).map OrbitTicket.ordinary ++
      (u.second.requests u.readChart).map OrbitTicket.preliminary := by
  exact trace_stage u.raised (u.task.orbitSecond u.s.x.F u.w)
    ((u.task.orbitCounts u.s.x.F u.w).fee u.s.a.t.rates.operation) u.answers

theorem answer_eq :
    Jobs.vectorReply u.N (u.submitted.run u.answers) = u.lastWord u.readChart := by
  exact congrArg (Jobs.vectorReply u.N) (run_stage u.raised (u.task.orbitSecond u.s.x.F u.w)
    ((u.task.orbitCounts u.s.x.F u.w).fee u.s.a.t.rates.operation) u.answers)

variable (r : u.Request) (hr : r ∈ u.second.requests u.readChart)
include hr

theorem preliminary_used : OrbitTicket.preliminary r ∈ u.path := by
  rw [u.path_eq]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem fits : u.routes.fits r :=
  u.admissible (.preliminary r) (u.preliminary_used r hr)

set_option maxHeartbeats 800000 in
theorem chart_good (hf : u.Valid) :
    u.task.OrbitGood u.s.x.F u.w u.hn r (u.readChart r) := by
  have hv := u.routes.route_valid u.bridge u.s.a.go u.s.a.f u.submitted
    (fun z _ => hf z)
    (fun _ _ valid => u.s.a.P.correct _ u.s.a.f
      (program_correct u.s.a.S u.s.a.h u.s.a.T u.s.a.L) valid)
    (.preliminary r) (u.preliminary_used r hr) (u.fits r hr)
  have hd := u.task.orbitSecond_direct u.s.x.F u.w u.hn u.pair u.readChart
    (u.pair_exact hf) r hr
  exact hv hd

theorem preliminary_message (ok : u.Registered) :
    u.wireEvent (.preliminary r) =
      (u.chartAsk r,Jobs.response u.Cover.subtype (u.readChart r)) := by
  have fit := u.fits r hr
  have he := ok r fit
  dsimp only [wireEvent,incoming,outgoing,Orbit.incoming,Orbit.outgoing,readChart,answers,
    OrbitSolver.Routes.answer,Query.induced,OrbitSolver.Routes.send]
  simp only [dite_eq_left fit,Query.run_bind,Query.run]
  exact Prod.ext he.1 (he.2 _)

omit hr in
theorem log_eq (ok : u.Registered) :
    u.path.map u.wireEvent = u.fullLog u.readChart := by
  rw [u.path_eq,List.map_append,List.map_map,List.map_map]
  exact congrArg₂ List.append (List.map_congr_left fun z _ => u.ordinary_message z)
    (List.map_congr_left fun y hy => u.preliminary_message y hy ok)

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
