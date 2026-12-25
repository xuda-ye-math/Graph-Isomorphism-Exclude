module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Charge
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Replay
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Promotion

@[expose] public section

/-!
# Installing the unpromoted service at the actual occurrence
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary.Completion

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}

namespace Replay

theorem original {p : GI.Bound.Monomial} (u : Replay T p) :
    u.sample = ⟨u.x.d,u.x.hd,topWord u.x.n u.x.q u.x.t,
      Jobs.response u.x.u (u.x.service.run u.x.f),
      (u.x.service.requests u.x.f).map (Promoted.message (Codec.nat.put u.x.n) u.x.f)⟩ := by
  unfold sample Problem.log Problem.reply
  rw [u.x.service_eq]
  rfl

end Replay

namespace Installed

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e)
    (x : Window (a.site y)) (q : x.Question) (h : Live x q)
    (s : Ticket.Top q) (hs : q.request.branch = .top s)

abbrev occurrence : Occurrence := ⟨a.site y,x,q,h,s,hs⟩

theorem sample (rate : (a.site y).t.rates = ρ)
    (actual : HEq (a.site y).S.tables (T d hd)) :
    ∀ p : GI.Bound.Monomial, OrbitSolver.domain t = p →
    ∃ u : Replay T p, u.sample = (occurrence a y x q h s hs).sample := by
  rintro _ rfl
  let permit := (U.h.confined a.j).toRulesWithin.trans (t.other_within a.j)
  let service := (Frame.Enumeration.Top.equations x.exact U.S.tables U.S.correct U.S.priced
    U.S.models).run q s
  have localRun : Raised.TopService.Confined service :=
    Frame.Enumeration.Top.confined x.exact U.S.tables U.S.correct U.S.priced U.S.models q s
  obtain ⟨f,hr,hq,hv⟩ := Promoted.simulation x.scope permit a.f (Codec.nat.put a.j.measure)
    service localRun
  let v : Visit := ⟨d,hd,x.u,x.F,x.exact,k,q,s,t.rates,U.S.tables,U.S.correct,U.S.priced,
    U.S.models,f,a.j.measure⟩
  have valid : v.b.clean := by
    unfold Problem.clean
    rw [v.service_eq]
    exact hv (fun z _ => a.hf z)
  let u : Replay T (OrbitSolver.domain t) := ⟨v,valid,rate,actual,x.scope.measure⟩
  refine ⟨u,u.original.trans ?_⟩
  have h₁ : (x.top.run q s).run a.f = u.x.service.run u.x.f := hr
  have h₂ : (occurrence a y x q h s hs).log =
      (u.x.service.requests u.x.f).map (Promoted.message (Codec.nat.put u.x.n) u.x.f) := hq
  exact congrArg₂ (fun z l => (⟨u.x.d,u.x.hd,topWord u.x.n u.x.q u.x.t,
    Jobs.response u.x.u z,l⟩ : Layers.Source)) h₁.symm h₂.symm

end Installed

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
