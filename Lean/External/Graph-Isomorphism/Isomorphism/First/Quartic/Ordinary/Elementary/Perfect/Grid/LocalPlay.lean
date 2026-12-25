module

public import Isomorphism.SingleExponential.Ordinary.Selected
public import Isomorphism.First.Enumeration.Nonprincipal
public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.LocalJob

@[expose] public section

/-!
# Actual execution of a local table request

The first search has exposed a seed. The direct table is now visible
in the canonical numbering, and every external question and answer
goes through the all-local split of that numbering.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers

namespace Source

variable (u : Source)

abbrev Command (X : Type) := Query (fun z : u.Short => z.val.Reply) X

abbrev trace (f : u.Answers) {X : Type} (x : u.Command X) : Script :=
  (x.requests f).map (u.message f)

abbrev clean (f : u.Answers) {X : Type} (x : u.Command X) :=
  ∀ z ∈ x.requests f, z.val.Good (f z)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include hw ha hb

variable (f : ∀ i, (u i).Answers)
variable (z : ∀ i, ((u i).equation (a i) (b i)).Seed)
    (hz : ∀ i, ((u i).first (a i) (b i)).out = .inr (z i))

include hz

set_option maxHeartbeats 530000 in
theorem table_input (hd : Num Γ (fun i => (u i).s.a.d)) :
    Word Γ (fun i => ((u i).call (a i) (b i) (f i) (z i)).session.input) := by
  by_cases hα : Nonempty α
  case neg => exact (Word.const Γ []).congr fun i => (hα ⟨i⟩).elim
  have q := (h.follow hw a b ha hb z hz).selectedPacket (h.frame hw a b ha hb)
    (fun i => (u i).simple (a i)) (fun i => (u i).nonprincipal (a i) (b i))
    (u hα.some).s.a.S.models hd (fun i => (u i).s.a.hd) hw (fun i => (u i).classBound (a i))
  apply q.congr
  intro i
  rfl

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).s.a.t.rates = r)
    (actual : ∀ i, HEq (u i).s.a.S.tables (T (u i).s.a.d (u i).s.a.hd))
    (hd : Num Γ (fun i => (u i).s.a.d))

set_option maxHeartbeats 450000 in
theorem table_given : TableLocal.Given Γ
    (fun i => ((u i).call (a i) (b i) (f i) (z i)).R)
    (fun i => OrbitSolver.split ((u i).classBound (a i))) := by
  have d := (h.follow hw a b ha hb z hz).directGiven (fun i => (u i).classBound (a i))
  dsimp only [Source.call]
  exact d

include good rate actual hd

set_option maxHeartbeats 820000 in
theorem call_play
    (hf : ∀ i, ((u i).call (a i) (b i) (f i) (z i)).valid) :
    Plays Γ (fun i => ((u i).call (a i) (b i) (f i) (z i)).log)
      (fun i => ((u i).call (a i) (b i) (f i) (z i)).answer) := by
  let x := fun i => (u i).call (a i) (b i) (f i) (z i)
  have header : Word Γ (fun i => (x i).header) :=
    (Word.bit Γ false).append h.basic.measure.put
  have split := h.table_given hw a b ha hb f z hz
  exact good.split x (fun i => (u i).s.a.hd) rate actual hd hw
    (h.table_input hw a b ha hb f z hz hd) hf header
    (fun i => OrbitSolver.split ((u i).classBound (a i))) (fun _ => rfl) split

set_option maxHeartbeats 420000 in
theorem table_play
    (hf : ∀ i, (u i).clean (f i) ((u i).table (a i) (b i) (z i))) :
    Plays Γ (fun i => (u i).trace (f i) ((u i).table (a i) (b i) (z i)))
      (fun i => Solvable.reply ((u i).localAction (a i))
        (((u i).table (a i) (b i) (z i)).run (f i))) := by
  have run := h.call_play hw a b ha hb f z hz good rate actual hd hf
  exact run.congr (fun i => (u i).call_log (a i) (b i) (f i) (z i))
    (fun i => (u i).call_answer (a i) (b i) (f i) (z i))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

