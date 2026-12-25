module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.First
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Promotion

@[expose] public section

/-!
# Executing the first part on the original short port

All local questions are confined to the permitted index. The same
headers and byte strings therefore serve both before and after the
change of frame. Only the admissibility proofs differ.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers

section

open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Raised.TopService

private theorem lift_simulation {d e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {c q : Rules} {α : Type}
    (scope : R.Raised F p e) (permit : RulesWithin j (budget q p e) c)
    (f : R.ShortAnswers c) (header : Bits) (A : F.ShortProgram q α) (h : OrbitSolver.Limited A) :
    ∃ g : F.ShortAnswers q,
      (h.lift scope permit).run f = A.run g ∧
      ((h.lift scope permit).requests f).map (Promoted.message header f) =
        (A.requests g).map (Promoted.message header g) ∧
      (ValidShort f (h.lift scope permit) → ValidShort g A) :=
  Promoted.simulation scope permit f header A h.confined

end

namespace Source

variable (u : Source)

abbrev limited : OrbitSolver.Limited u.firstPart := u.task.orbitFirst_only u.s.x.F u.w u.hn u.s.active
  u.s.q.inside u.s.x.exact u.support u.s.a.S.tables u.s.a.S.models.aut

abbrev raised := u.limited.lift u.s.x.scope (u.s.a.h.orbit u.s.a.j).root

abbrev raisedLog := (u.raised.requests u.s.a.f).map (Promoted.message u.header u.s.a.f)

abbrev pair := u.raised.run u.s.a.f

abbrev Valid := ∀ z : u.s.a.R.Request u.s.a.t.rules, z.val.Good (u.s.a.f z)

theorem simulation (hf : u.Valid) :
    ∃ f : u.Answers, u.pair = u.firstPart.run f ∧
      u.raisedLog = u.trace f u.firstPart ∧ u.clean f u.firstPart := by
  obtain ⟨f,hr,hl,hv⟩ := lift_simulation (q := u.rules) (α := u.Pair) u.s.x.scope (u.s.a.h.orbit u.s.a.j).root
    u.s.a.f u.header u.firstPart u.limited
  exact ⟨f,hr,hl,hv (fun z _ => hf z)⟩

theorem pair_exact (hf : u.Valid) : u.task.OrbitExact u.s.x.F u.w u.pair := by
  obtain ⟨f,hr,_,hg⟩ := u.simulation hf
  rw [hr]
  exact u.task.orbitFirst_exact u.s.x.F u.w u.hn u.s.active u.s.q.inside u.s.x.exact
    u.support u.s.a.S.tables u.s.a.S.models.aut f u.s.a.S.correct u.s.a.S.priced hg

theorem pair_short (hf : u.Valid) : u.task.OrbitShort u.s.x.F u.w u.pair := by
  obtain ⟨f,hr,_,_⟩ := u.simulation hf
  rw [hr]
  exact u.task.orbitFirst_short u.s.x.F u.w u.hn u.s.active u.s.q.inside u.s.x.exact
    u.support u.s.a.S.tables u.s.a.S.models.aut f

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).s.a.t.rates = r)
    (actual : ∀ i, HEq (u i).s.a.S.tables (T (u i).s.a.d (u i).s.a.hd))
    (hd : Num Γ (fun i => (u i).s.a.d))

include good rate actual hd

theorem play_raised (hf : ∀ i, (u i).Valid) :
    Plays Γ (fun i => (u i).raisedLog) (fun i => (u i).pairWord (u i).pair) := by
  choose f hr hl hv using fun i => (u i).simulation (hf i)
  exact (h.play_first hw f good rate actual hd hv).congr
    (fun i => (hl i).symm) (fun i => congrArg (u i).pairWord (hr i).symm)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

