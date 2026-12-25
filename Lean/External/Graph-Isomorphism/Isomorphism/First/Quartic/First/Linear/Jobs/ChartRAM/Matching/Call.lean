module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Recover
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Test
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Pair
public import GIReduce.Abelian.Preliminary.Quartic.Match.Dispatch

@[expose] public section

/-!
# A matching call and its two rejection branches

The options are proofs about the selected window. The formulas
receive the chart, the table port and its ordinary size parameters.
The common-top test precedes the independence test, just as in the
matching fragment.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.Faithful.Ordinary GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)

namespace Matching

structure Call (r : Tables.Rates) where
  x : Layer
  U : Numbered x.d x.X.s x.X.Q
  hu : U.action = x.X.top
  M : x.X.Lift
  hM : x.X.Computed M
  j : Internal x.d
  F : Frame j
  c : Rules
  table : Tables.Reduction r x.d
  f : F.ShortAnswers c
  header : Bits
  p : GI.Bound.Monomial
  access : ∀ hs : x.sameTop U M = true, (x.pair U M hs).FocusOptions F c r p x.width

namespace Call

variable {r : Tables.Rates} (u : Call r)

abbrev port : Port r := ⟨u.x.d,u.j,u.F,u.c,u.table,u.f,u.header⟩
abbrev same := u.x.sameTop u.U u.M
abbrev pair (hs : u.same = true) := u.x.pair u.U u.M hs
abbrev GroupAt (hs : u.same = true) := u.x.pairGroup u.U u.M hs
abbrev Reply := Option (GeneratorCoset u.x.X.H)

variable (hs : u.same = true)

def localRun (ok : (u.pair hs).test = true) :
    u.port.Program (Option (GeneratorCoset (u.GroupAt hs))) :=
  letI := (u.pair hs).faithful.decidableEq
  (u.pair hs).focusDispatch u.table (u.access hs) ok 1 u.x.shift

abbrev decode (a : Option (GeneratorCoset (u.GroupAt hs))) : u.Reply :=
  u.x.X.C.packed (u.x.recover u.U u.M hs a)

def dispatch : u.port.Program u.Reply :=
  if ok : (u.pair hs).test = true then
    (u.localRun hs ok).bind (fun a => .done (u.decode hs a))
  else .charge ((u.pair hs).testFee r.operation) (.done none)

def program : u.port.Program u.Reply :=
  if h : u.same = true then u.dispatch h else .done none

abbrev log := u.port.log u.program
abbrev word := reply u.x.X.cover (u.port.output u.program)

end Call

variable {r : Tables.Rates} {α β : Type} {Γ : Context α}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {u : α → Call r}

structure Known (Γ : Context α) (u : α → Call r)
    (T : ∀ d, 5 ≤ d → Tables.Reduction r d) : Prop where
  control : Control Γ (fun i => (u i).x)
  ports : Ports Γ (fun i => (u i).port) T

namespace Known

variable (h : Known Γ u T)
include h

theorem reindex (e : β → α) : Known (Γ.reindex e) (fun i => u (e i)) T :=
  ⟨h.control.reindex e,h.ports.reindex e⟩

theorem same : Num Γ (fun i => bit ((u i).same = true)) :=
  h.control.sameTop (fun i => (u i).U) (fun i => (u i).hu)
    (fun i => (u i).M) (fun i => (u i).hM)

theorem data (hs : ∀ i, (u i).same = true) :
    GI.RAM.Quartic.Focus.PairData Γ (fun i => (u i).pair (hs i)) :=
  h.control.pair (fun i => (u i).U) (fun i => (u i).hu)
    (fun i => (u i).M) (fun i => (u i).hM) hs h.ports.degree

theorem test (hs : ∀ i, (u i).same = true) :
    Num Γ (fun i => bit (((u i).pair (hs i)).test = true)) :=
  (h.data hs).test

end Known
end Matching
end GI.Quartic.Large.Linear.Jobs.ChartRAM


