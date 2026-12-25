module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Values
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Exact
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Exact
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.First

@[expose] public section

/-!
# A complete chart script from the recorded stages

Only the ordinary comparison can occur on an unselected chart.
Choose an empty script for its unused center requests. On a selected
chart each stage records precisely its own mixed children and its own
external questions. Flattening in query order preserves repetitions.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

namespace Site

variable (y : Site)

abbrev TestAt := Stage y.x.H y.x.H y.x.H
abbrev Result := Option (GeneratorCoset y.x.H)
abbrev Pair := GeneratorCoset (y.x.H × y.x.H)
abbrev Program := GI.Query (@Stage.Reply y.x.H y.x.H y.x.H) y.Result
abbrev transcript : y.Program := y.x.C.transcript y.x.r y.x.M
abbrev tests (q : y.Program) := q.requests y.value
abbrev raw (q : y.Program) := q.run y.value
abbrev output (q : y.Program) := reply y.x.H.subtype (y.raw q)
abbrev response := reply y.x.H.subtype (y.x.C.packed (y.raw y.transcript))

structure Schedule where
  events : y.TestAt → Script
  matching : ∀ hs : y.x.C.selected = true, ∀ z, events (.matching z) = (y.a.call hs).log
  ordinary : ∀ z, y.x.OrdinaryAnswer y.a.hd y.mask z (events (.ordinary z))
    (y.value (.ordinary z))
  centers : ∀ hs : y.x.C.selected = true, ∀ p, (y.twin hs).Answers y.a.hd y.mask p
    (events (.centers p)) (y.value (.centers p))
  records : ∀ z ∈ y.tests y.transcript, y.Records z (events z)

theorem selected_center (p : y.Pair) (hp : .centers p ∈ y.tests y.transcript) :
    y.x.C.selected = true := by
  by_contra hn
  unfold tests transcript Cover.Chart.transcript Cover.Chart.run at hp
  rw [ite_eq_right hn] at hp
  change Stage.centers p ∈ [Stage.ordinary y.x.simple] at hp
  simp at hp

theorem scheduled : Nonempty y.Schedule := by
  choose ord ho so using y.ordinary
  have all (p : y.Pair) : ∃ l : Script, ∀ hs : y.x.C.selected = true,
      y.Records (.centers p) l ∧
      (y.twin hs).Answers y.a.hd y.mask p l (y.value (.centers p)) := by
    by_cases hs : y.x.C.selected = true
    · obtain ⟨l,hl⟩ := y.centers hs p
      exact ⟨l,fun _ => hl⟩
    exact ⟨[],fun h => (hs h).elim⟩
  choose last hl using all
  let log : y.TestAt → Script
    | .matching _ => if hs : y.x.C.selected = true then (y.a.call hs).log else []
    | .ordinary z => ord z
    | .centers p => last p
  have first (hs : y.x.C.selected = true) (z : Test y.x.H) :
      log (.matching z) = (y.a.call hs).log := dite_eq_left hs
  refine ⟨log,first,so,fun hs p => (hl p hs).2,?_⟩
  intro s h
  cases s with
  | matching z =>
    have hs := (y.x.C.first_occurs y.x.r y.x.M y.value z h).1
    rw [first hs z]
    exact (y.matching hs z).1
  | ordinary z => exact ho z
  | centers p => exact (hl p (y.selected_center p h)).1

namespace Schedule

variable {y} (s : y.Schedule)

abbrev log (p : y.Program) := (y.tests p).flatMap s.events
abbrev script := s.log y.transcript

theorem visible :
    Callback.visible y.A y.P y.a.f y.node (y.handlers.visits y.a.f)
      (y.handlers.body.requests y.a.f) s.script := by
  unfold PairedController.body
  erw [GI.Query.requests_substitute]
  exact Callback.Records.flatMap (fun z => (y.piece z).visits y.a.f)
    (fun z => (y.piece z).body.requests y.a.f) s.events (y.tests y.transcript) s.records

end Schedule

theorem run : y.handlers.body.run y.a.f = y.raw y.transcript := by
  unfold PairedController.body
  erw [GI.Query.run_substitute]
  rfl

end Site
end GI.Quartic.Large.Linear.Jobs.ChartRAM
