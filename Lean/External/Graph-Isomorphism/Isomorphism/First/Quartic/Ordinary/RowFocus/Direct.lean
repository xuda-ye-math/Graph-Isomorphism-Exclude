module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Computes

@[expose] public section

/-!
# The ordinary call for the final grouped table

The same implementation supplies both the direct call and each split
call inside the walk. The caller gives the universal table reduction,
the invocation header and the correctness of the actual answers.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers


variable {r : Tables.Rates}

namespace Port

variable (x : Port r) {G : Type} [Group G] {s : ℕ} (R : Numbered x.d s G)
    (t : Tables.Input G) (h : Table.Limits x.F x.c r R t)

def direct : TableRAM.Call where
  d := x.d
  s := s
  G := G
  R := R
  t := t
  r := r
  T := x.T
  j := x.j
  F := x.F
  c := x.c
  mode := .direct
  support := h
  f := x.f
  header := x.header

theorem direct_valid (ok : ∀ q : x.Task, q.val.Good (x.f q)) : (x.direct R t h).valid :=
  fun q _ => ok q

end Port

variable {α : Type} {Γ : Formula.Context α} {x : α → Port r}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

structure Ports (Γ : Formula.Context α) (x : α → Port r)
    (T : ∀ d, 5 ≤ d → Tables.Reduction r d) : Prop where
  hd : ∀ i, 5 ≤ (x i).d
  actual : ∀ i, (x i).T = T (x i).d (hd i)
  run : TableRAM.EnumerationComputes T Timing.work
  correct : ∀ i, (x i).T.Correct
  degree : Num Γ (fun i => (x i).d)
  scale : Num Γ (fun i => Timing.work (x i).d)
  header : Word Γ (fun i => (x i).header)
  good : ∀ i (q : (x i).Task), q.val.Good ((x i).f q)

namespace Ports

variable (h : Ports Γ x T)
include h

theorem reindex {β : Type} (e : β → α) :
    Ports (Γ.reindex e) (fun b => x (e b)) T :=
  ⟨fun b => h.hd (e b),fun b => h.actual (e b),h.run,fun b => h.correct (e b),
    h.degree.reindex e,h.scale.reindex e,h.header.reindex e,fun b => h.good (e b)⟩

theorem priced (i : α) : (x i).T.Priced := by
  rw [h.actual i]
  exact h.run.priced _ _

theorem tables : TablesAt Γ x :=
  TablesAt.ofComputes (x := x) h.run h.hd h.actual h.degree h.scale h.header h.good

theorem direct {G : α → Type} [∀ b, Group (G b)] {s : α → ℕ}
    (R : ∀ b, Numbered (x b).d (s b) (G b)) (t : ∀ b, Tables.Input (G b))
    (ready : ∀ b, Table.Limits (x b).F (x b).c r (R b) (t b))
    (hw : Word Γ (fun b => ((t b).packet (R b)).encode)) :
    Plays Γ (fun b => (x b).log (Table.run (x b).T (ready b)))
      (fun b => QuarticJoined.reply (R b) ((x b).output (Table.run (x b).T (ready b)))) := by
  let y := fun b => (x b).direct (R b) (t b) (ready b)
  exact h.run.direct y h.hd (fun _ => rfl) (fun b => heq_of_eq (h.actual b))
    h.degree h.scale hw (fun b => (x b).direct_valid _ _ _ (h.good b)) h.header (fun _ => rfl)

end Ports
end GI.Quartic.OrdinaryRAM.Regular.RowFocus

