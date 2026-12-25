module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Registered
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Runner

@[expose] public section

/-!
# The nonprincipal arm of the installed elementary controller

The same routine handles every occurrence at every admissible degree.
It is selected from the table family, the fixed billing plan and the
layer routine, before the invocation or the credit is known.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary.Task GI.Tasks

namespace Source

variable (u : Source)

theorem execute {m : ℕ} {r : Routine} {c : Controller} {N : ℕ}
    (run : u.Scheduled m r c.layers N (u.lastWord u.readChart)) :
    Executes u.s.a u.s.a.visible m c N r u.input (Jobs.vectorReply u.N)
      (observe u.s.a (u.s.x.orbit u.s.q u.s.active u.s.live u.w u.hn)) := by
  have h := u.s.x.orbit_run u.eqn u.s.live.inside u.w u.hn u.s.a.visible m r.code
    u.input (Jobs.vectorReply u.N) (c.layers.fee N) (r.fee N) (u.to_program run)
  dsimp only [Executes,observe,Window.orbit]
  dsimp only [eqn] at h
  exact h

end Source

theorem orbit_program (t₀ : Raised.Plan) {ρ : Tables.Rates}
    (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) (good : TableRAM.EnumerationComputes T Timing.work)
    (layer : Routine) (m : ℕ) : Provides t₀ T layer m OrbitAt := by
  obtain ⟨r,run⟩ := runner t₀ good layer m
  refine ⟨r,?_⟩
  intro d e k hd t U a y c N rate actual hc res bill x q h ha w hn hs
  let u := issued a y x q h ha w hn hs
  have ht := run u N rate actual (registered a y x q h ha w hn hs) res bill
  rw [← hc] at ht
  have hr := u.execute (c := c) ht
  dsimp only [u,issued,Source.input,Source.N,Principal.Source.N] at hr
  exact hr

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
