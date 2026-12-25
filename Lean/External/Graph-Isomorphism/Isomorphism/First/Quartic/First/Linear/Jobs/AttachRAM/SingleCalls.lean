module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Comparison

@[expose] public section

/-!
# Exact ordinary scripts in the two single-call branches

In both branches we filter the returned coset by the original left
side and compress it once more in the chart action. Neither operation
contributes a request or a visit.
-/

noncomputable section


namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Trial

variable (x : Trial)

def direct (h : ¬ x.blank) : Callback.FrameJob where
  d := x.d
  hd := x.hd
  measure := x.measure
  n := x.n
  s := x.s
  H := x.H
  Q := x.Q
  I := x.I
  C := x.C
  B := x.B
  gen := x.gen
  N := x.C.invisible
  L := x.L
  mask := x.masked
  G := x.G
  K := x.K
  q := x.q
  π := x.π
  e := x.e
  cut := x.valid.plain_cut
  geometry := ⟨x.action,x.degree,x.linked,x.valid.present h x.uniform⟩
  gamma := x.gamma
  z := x.z

def DirectAnswer (h : ¬ x.blank) (l : Script) (b : Tables.Answer x.H) : Prop :=
  ∃ r, (x.direct h).Answers l r ∧ b = x.C.packed r

namespace Input

section
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]
variable {α β : Type} {Γ : Formula.Context α} {x : α → Trial} (h : Input Γ x)

include h

variable (hn : ∀ i, ¬ (x i).blank)

theorem presentation : Callback.Presentation Γ (fun i => (x i).direct (hn i)) :=
  ⟨h.degree,h.work,h.data.measure,h.data.degree,h.data.topDegree,(h.given hn).key,h.cover,h.top,
    h.roots,h.invisible,h.left,h.right⟩

end

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]
variable {α β : Type} {Γ : Formula.Context α} {x : α → Trial} (h : Input Γ x)

include h

variable (hn : ∀ i, ¬ (x i).blank)

theorem runDirect (W : Traversal) (l : α → Script) (b : ∀ i, Tables.Answer (x i).H)
    (ans : ∀ i, (x i).DirectAnswer (hn i) (l i) (b i)) :
    Plays Γ l (fun i => reply (x i).H.subtype (b i)) := by
  choose r solved hb using ans
  have hw := (h.presentation hn).run W l r solved
  apply Plays.finish hw
  intro β e recv
  apply ((h.reindex e).packed (fun i => r (e i)) recv).congr
  intro i
  exact congrArg (reply (x (e i)).H.subtype) (hb (e i)).symm

end Input

end Trial

namespace Comparison

variable (y : Comparison)

theorem direct_call (h : ¬ y.x.blank) (hs : y.x.C.selected ≠ true) :
    ∃ l : Script, y.observes y.program l ∧ y.x.DirectAnswer h l (y.answer y.program) := by
  rw [y.small_eq h hs]
  let job := y.x.direct h
  have cheap := y.x.valid.inexpensive y.S.models y.adm hs
  have edge := y.x.valid.cheapAccount y.x.B y.x.gen y.x.gamma y.x.z y.x.L
    ⟨y.x.action,y.x.degree,y.x.linked,y.rows h⟩ y.hw cheap (A := Mixed.factor y.x.d y.e)
  have full : True → y.gate → listGroup y.x.C.invisible ≤ listGroup y.x.z.right.generators :=
    fun _ => y.full
  let p := job.dispatch y.P y.node y.S.models y.S.estimates y.price y.reach y.hl edge.1 edge.2 full
  obtain ⟨l,vis,ans⟩ := job.physical y.A y.P y.f y.node y.S.models y.S.estimates y.price
    y.reach y.hl edge.1 edge.2 full y.size y.good
  let packed := p.body.bind (fun b => .done (y.x.C.packed b))
  refine ⟨l,?_,p.body.run y.f,ans,?_⟩
  · change Callback.visible y.A y.P y.f y.node (p.visits y.f) (packed.requests y.f) l
    unfold packed
    erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil]
    exact vis
  change packed.run y.f = _
  unfold packed
  erw [GI.Query.run_bind,GI.Query.run]

theorem blank_call (h : y.x.blank) :
    ∃ l : Script, y.observes y.program l ∧ y.x.BlankAnswer h l (y.answer y.program) := by
  rw [y.empty_eq h]
  have he := (y.x.erased h).frame_exact y.x.B y.x.gen y.x.gamma y.x.z y.x.C.erasedLayout
    (y.x.eraseGeometry h)
  have hc := (y.x.erased h).job_compact y.x.B y.x.gen y.x.gamma y.x.z
  have edge := y.x.valid.trivialAccount y.x.B y.x.gen y.x.gamma y.x.z y.x.action y.x.degree
    (y.x.valid.blank_iff.mp h) (v := y.v) (w := y.w) (A := Mixed.factor y.x.d y.e)
  let p := Mixed.reentry y.go y.S.models y.S.estimates y.price y.x.hd y.reach y.hl
    (y.x.F h) he hc edge.2
  obtain ⟨l,vis,desc⟩ := Callback.exchange y.A y.P y.f y.node y.S.models y.S.estimates y.price
    y.x.hd y.reach y.hl (y.x.F h) he hc edge.2 y.good
  let filtered := p.body.bind (fun b => .done (y.x.recovered b))
  let packed := filtered.bind (fun b => .done (y.x.C.packed b))
  refine ⟨l,?_,p.body.run y.f,?_,?_⟩
  · change Callback.visible y.A y.P y.f y.node (p.visits y.f) (packed.requests y.f) l
    unfold packed filtered
    erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil,
      GI.Query.requests_bind,GI.Query.requests,List.append_nil]
    exact vis
  · unfold Trial.terminal
    rw [y.size]
    exact desc
  change packed.run y.f = _
  unfold packed filtered
  erw [GI.Query.run_bind,GI.Query.run,GI.Query.run_bind,GI.Query.run]

end Comparison

end GI.Quartic.Large.Linear.Jobs.AttachRAM
