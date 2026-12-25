module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.TopCall

@[expose] public section

/-!
# The complete first part of a nonprincipal orbit dialogue

The first part returns both the grid of restored entries and the
top table answer. These are the two arguments of the subsequent
preliminary computation. Frame the grid so it can be read back
without knowing its length in advance.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers GI.RAM.Quartic.Aligned.Common

namespace Source

variable (u : Source)

abbrev Pair := u.task.OrbitPair u.s.x.F u.w

def pairWord (z : u.Pair) :=
  Driver.frame (matrix (Jobs.cover u.N) z.1) ++ Solvable.reply u.projected.action z.2

abbrev firstPart := u.task.orbitFirst u.s.x.F u.w u.hn u.s.active u.s.q.inside u.s.x.exact
  u.support u.s.a.S.tables u.s.a.S.models.aut

variable (f : u.Answers)

theorem first_requests : u.firstPart.requests f =
    u.grid.requests f ++ (u.finish f).requests f := by
  dsimp only [firstPart,Elementary.Task.orbitFirst]
  rw [Query.requests_bind,Query.requests_bind,
    Query.requests,List.append_nil]

theorem first_result : u.firstPart.run f = (u.entries f,(u.finish f).run f) := by
  dsimp only [firstPart,Elementary.Task.orbitFirst]
  rw [Query.run_bind,Query.run_bind,Query.run]

theorem first_trace : u.trace f u.grid ++ u.trace f (u.finish f) = u.trace f u.firstPart := by
  unfold trace
  rw [u.first_requests,List.map_append]

variable (hf : u.clean f u.firstPart)
include hf

theorem grid_clean : u.clean f u.grid := by
  intro q hq
  exact hf q ((u.first_requests f).symm ▸ List.mem_append_left _ hq)

theorem top_clean : u.clean f (u.finish f) := by
  intro q hq
  exact hf q ((u.first_requests f).symm ▸ List.mem_append_right _ hq)

omit hf in
theorem first_word :
    Driver.frame (u.gridWord f) ++ u.topReply f = u.pairWord (u.firstPart.run f) := by
  rw [u.first_result]
  dsimp only [pairWord,gridWord,topReply]

end Source

private theorem combine {α : Type} {Γ : Formula.Context α} {l r : α → Script} {x y : α → Bits}
    (first : Plays Γ l x)
    (second : ∀ {β : Type} (e : β → α), Word (Γ.reindex e) (fun i => x (e i)) →
      Plays (Γ.reindex e) (fun i => r (e i)) (fun i => y (e i))) :
    Plays Γ (fun i => l i ++ r i) (fun i => Driver.frame (x i) ++ y i) := by
  apply first.bind
  intro β e M
  exact (second e M).finish fun g answer => (Fields.frame_word (M.reindex g)).append answer

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d)) (f : ∀ i, (u i).Answers)

include hw

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).s.a.t.rates = r)
    (actual : ∀ i, HEq (u i).s.a.S.tables (T (u i).s.a.d (u i).s.a.hd))
    (hd : Num Γ (fun i => (u i).s.a.d))

include good rate actual hd

theorem play_top (M : Word Γ (fun i => (u i).gridWord (f i)))
    (hf : ∀ i, (u i).clean (f i) (u i).grid)
    (ht : ∀ i, (u i).clean (f i) ((u i).finish (f i))) :
    Plays Γ (fun i => (u i).trace (f i) ((u i).finish (f i)))
      (fun i => (u i).topReply (f i)) := by
  let x := fun i => (u i).topCall (f i) (hf i)
  have header : Word Γ (fun i => (x i).header) :=
    (Word.bit Γ false).append h.basic.measure.put
  have packet : Word Γ (fun i => (x i).session.input) := by
    dsimp only [x,Source.topCall,TableRAM.Call.session,TableRAM.Session.input]
    exact h.checked_packet f M hf
  have run := good.direct x (fun i => (u i).s.a.hd) rate actual hd hw packet
    (fun i => (u i).top_valid (f i) (hf i) (ht i)) header (fun _ => rfl)
  exact run.congr (fun i => (u i).top_log (f i) (hf i))
    (fun i => (u i).top_answer (f i) (hf i) (ht i))

set_option maxHeartbeats 480000 in
theorem play_first (hf : ∀ i, (u i).clean (f i) (u i).firstPart) :
    Plays Γ (fun i => (u i).trace (f i) (u i).firstPart)
      (fun i => (u i).pairWord ((u i).firstPart.run (f i))) := by
  have hg := fun i => (u i).grid_clean (f i) (hf i)
  have ht := fun i => (u i).top_clean (f i) (hf i)
  have grid := h.play_grid hw f good rate actual hd hg
  let out := fun i => Driver.frame ((u i).gridWord (f i)) ++ (u i).topReply (f i)
  have parts : Plays Γ (fun i => (u i).trace (f i) (u i).grid ++
      (u i).trace (f i) ((u i).finish (f i))) out := by
    apply combine (y := fun i => (u i).topReply (f i)) grid
    intro β e M
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).play_top
      (hw.reindex e) (fun i => f (e i)) good (fun i => rate (e i))
      (fun i => actual (e i)) (hd.reindex e) M (fun i => hg (e i)) (fun i => ht (e i))
  exact parts.congr (fun i => (u i).first_trace (f i)) (fun i => (u i).first_word (f i))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

