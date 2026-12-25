module

public import GIReduce.Bound.Enumeration.Source.Active
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GITheory.Bound.Enumeration.Scale
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Point
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Actual
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Rendered
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Survey
public import GIMachine.Quartic.Affine.Principal.Record
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Table

@[expose] public section

/-!
# A coordinate table over a relative cover

The ambient composition-factor bound applies to the quotient. No bound
on the full group is included in the physical input. The same table
definition and its kernel property are used by both callers.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate

structure RelativePoint (d : ℕ) where
  hd : 5 ≤ d
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [fin : Fintype P]
  [eq : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  view : Descent.View M u
  C : M.Chief
  main : GI.CFSG.Factors
  y : M.VectorPair

attribute [instance] RelativePoint.prime RelativePoint.fin RelativePoint.eq

namespace RelativePoint

variable {d : ℕ} (z : RelativePoint d)

abbrev table := z.C.enumerationPlan z.hd z.main
abbrev engine := z.C.enumerationTable z.hd z.main
abbrev grid := z.engine.input z.y
abbrev job := Affine.Principal.zeroJob z.M
abbrev left := Elimination.row z.M.coords.tests z.y.source
abbrev right := Elimination.row z.M.coords.tests z.y.target

theorem fixed : z.M.action.left.ker ≤ z.table.chart.labels.toPerm.ker :=
  z.C.enumerationTable_fixed z.hd z.main

end RelativePoint

structure RelativeShown {α : Type} (Γ : Context α) {d : α → ℕ} (z : ∀ i, RelativePoint (d i)) : Prop where
  degree : Num Γ d
  scale : Num Γ (fun i => GI.Enumeration.workScale (d i))
  data : Data Γ (M := fun i => (z i).M) (fun i => (z i).u) (fun i => (z i).job)
  survey : ChiefScan.Survey Γ (M := fun i => (z i).M) (fun i => (z i).u) (fun i => (z i).C)
  left : Word Γ (fun i => (z i).left)
  right : Word Γ (fun i => (z i).right)
  /-- An observable polynomial bound on the input to the mixed evaluation. -/
  weight : ∃ n : α → ℕ, Num Γ n ∧ ∀ i,
    2 ^ GI.Selection.omegaSum (fun a : (z i).C.activeSlots =>
      GI.Vector.Source.width ((z i).C.activeSeries.slotType a)) ≤
      (n i) ^ GI.Faithful.Ordinary.Elementary.Completion.Ticket.wideSlotExponent

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, RelativePoint (d i)}

theorem RelativeShown.pull (w : RelativeShown Γ z) {β : Type} {Δ : Context β} (e : β → α)
    (a : Γ.Key → Δ.Key) (he : ∀ k b, Δ.val (a k) b = Γ.val k (e b)) :
    RelativeShown Δ (fun b => z (e b)) :=
  ⟨w.degree.pull e a he,w.scale.pull e a he,w.data.pull e a he,w.survey.pull e a he,
    w.left.pull e a he,w.right.pull e a he,by
      obtain ⟨n,hn,h⟩ := w.weight
      exact ⟨fun i => n (e i),hn.pull e a he,fun i => h (e i)⟩⟩

theorem RelativeShown.reindex (w : RelativeShown Γ z) {β : Type} (e : β → α) :
    RelativeShown (Γ.reindex e) (fun b => z (e b)) :=
  w.pull e id (fun _ _ => rfl)

/-- The input chart must be generated with the actual numbering and cell words. -/
def RelativeRenders : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, RelativePoint (d i)),
    RelativeShown Γ z → Rendered Γ (fun i => (z i).u) (fun i => (z i).M.gens) (fun i => (z i).grid)

theorem RelativeShown.packet (w : RelativeShown Γ z) (render : RelativeRenders) :
    Word Γ (fun i =>
      (TablePacket.display (z i).u (z i).M.gens (z i).grid).encode) :=
  (render z w).display w.data.degree w.data.perms

/-- Both consumers use the same chief point, even when there is no
composition bound for the group on the relative cover. -/
def RelativePoint.point {d : ℕ} (z : RelativePoint d) : Point d where
  hd := z.hd
  p := z.p
  P := z.P
  M := z.M
  m := z.m
  u := z.u
  view := z.view
  C := z.C
  main := z.main
  y := z.y

theorem Renders.relative (h : Renders) : RelativeRenders := by
  intro α Γ d z w
  exact h (fun i => (z i).point) ⟨w.degree,w.scale,w.data,w.survey,w.left,w.right,w.weight⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
