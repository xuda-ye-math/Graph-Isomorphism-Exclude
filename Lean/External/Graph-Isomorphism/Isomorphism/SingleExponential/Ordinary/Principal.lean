module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Relative
public import Isomorphism.SingleExponential.Chief.Point
public import Isomorphism.SingleExponential.Ordinary.Timing
public import GIReduce.Bound.SingleExponential.Ordinary.Cells

@[expose] public section

/-!
# Principal tables on the selected clock

The point stores the original ordered chief data. Its two displays
differ only in the allowance available to the renderer. Extending the
proof of a cell budget leaves the generator lists and numbering fixed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate
open GI.Quartic.OrdinaryRAM (Timing)

section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]
variable {machineTime : ℕ → ℕ} [timing : Timing machineTime]

structure ShownAt {α : Type} (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i)) : Prop where
  degree : Num Γ d
  scale : Num Γ (fun i => Timing.work (d i))
  data : Data Γ (M := fun i => (z i).M) (fun i => (z i).u) (fun i => (z i).job)
  survey : ChiefScan.Survey Γ (M := fun i => (z i).M) (fun i => (z i).u) (fun i => (z i).C)
  left : Word Γ (fun i => (z i).left)
  right : Word Γ (fun i => (z i).right)
  /-- An observable polynomial bound on the input to the mixed evaluation. -/
  weight : ∃ n : α → ℕ, Num Γ n ∧ ∀ i,
    2 ^ GI.Selection.omegaSum (fun a : (z i).C.activeSlots =>
      GI.Vector.Source.width ((z i).C.activeSeries.slotType a)) ≤
      (n i) ^ GI.Faithful.Ordinary.Elementary.Completion.Ticket.wideSlotExponent

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

theorem ShownAt.pull (w : ShownAt Γ z) {β : Type} {Δ : Context β} (e : β → α)
    (a : Γ.Key → Δ.Key) (he : ∀ k b, Δ.val (a k) b = Γ.val k (e b)) :
    ShownAt Δ (fun b => z (e b)) :=
  ⟨w.degree.pull e a he,w.scale.pull e a he,w.data.pull e a he,w.survey.pull e a he,
    w.left.pull e a he,w.right.pull e a he,by
      obtain ⟨n,hn,h⟩ := w.weight
      exact ⟨fun i => n (e i),hn.pull e a he,fun i => h (e i)⟩⟩

theorem ShownAt.reindex (w : ShownAt Γ z) {β : Type} (e : β → α) :
    ShownAt (Γ.reindex e) (fun b => z (e b)) :=
  w.pull e id (fun _ _ => rfl)

/-- The input chart must be generated with the actual numbering and cell words. -/
def RendersAt : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, Point (d i)),
    ShownAt Γ z → Rendered Γ (fun i => (z i).u) (fun i => (z i).M.gens) (fun i => (z i).grid)

theorem ShownAt.packet (w : ShownAt Γ z) (render : RendersAt)
    (hg : ∀ i, GammaHat (d i) (z i).M.G) :
    Word Γ (fun i => ((z i).grid.packet ((z i).M.available (hg i))).encode) :=
  ((render z w).display w.data.degree w.data.perms).congr fun i =>
    congrArg Tables.Packet.encode (display_eq (z i).view (hg i) _)

end

section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]
variable {machineTime : ℕ → ℕ} [timing : Timing machineTime]

structure RelativeShownAt {α : Type} (Γ : Context α) {d : α → ℕ} (z : ∀ i, RelativePoint (d i)) : Prop where
  degree : Num Γ d
  scale : Num Γ (fun i => Timing.work (d i))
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

theorem RelativeShownAt.pull (w : RelativeShownAt Γ z) {β : Type} {Δ : Context β} (e : β → α)
    (a : Γ.Key → Δ.Key) (he : ∀ k b, Δ.val (a k) b = Γ.val k (e b)) :
    RelativeShownAt Δ (fun b => z (e b)) :=
  ⟨w.degree.pull e a he,w.scale.pull e a he,w.data.pull e a he,w.survey.pull e a he,
    w.left.pull e a he,w.right.pull e a he,by
      obtain ⟨n,hn,h⟩ := w.weight
      exact ⟨fun i => n (e i),hn.pull e a he,fun i => h (e i)⟩⟩

theorem RelativeShownAt.reindex (w : RelativeShownAt Γ z) {β : Type} (e : β → α) :
    RelativeShownAt (Γ.reindex e) (fun b => z (e b)) :=
  w.pull e id (fun _ _ => rfl)

/-- The input chart must be generated with the actual numbering and cell words. -/
def RelativeRendersAt : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, RelativePoint (d i)),
    RelativeShownAt Γ z → Rendered Γ (fun i => (z i).u) (fun i => (z i).M.gens) (fun i => (z i).grid)

theorem RelativeShownAt.packet (w : RelativeShownAt Γ z) (render : RelativeRendersAt) :
    Word Γ (fun i =>
      (TablePacket.display (z i).u (z i).M.gens (z i).grid).encode) :=
  (render z w).display w.data.degree w.data.perms

theorem RendersAt.relative (h : RendersAt) : RelativeRendersAt := by
  intro α Γ d z w
  exact h (fun i => (z i).point) ⟨w.degree,w.scale,w.data,w.survey,w.left,w.right,w.weight⟩

end

open GI.RAM.Auxiliary.SingleExponential (Solver Physical)
open GI.SingleExponential.Frames (structuralCells same_table)

theorem Renders.atDirect {β : ℕ} [GI.Enumeration.Cells β] (h : Renders) :
    letI := Timing.direct
    RendersAt := by
  let := Timing.direct
  intro α Γ d z w
  exact h z ⟨w.degree,w.scale,w.data,w.survey,w.left,w.right,w.weight⟩

def Point.short {d : ℕ} (z : Point d) : SingleExponential.Point d where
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

theorem rendersAt_short {β : ℕ} [GI.SingleExponential.Cells β]
    (main : GI.CFSG.Factors) (aux : Solver) (valid : Physical aux)
    (h : SingleExponential.Renders) :
    letI := Timing.chart main aux valid
    letI := structuralCells (β := β)
    RendersAt := by
  let := Timing.chart main aux valid
  let := structuralCells (β := β)
  intro α Γ d z w
  have e : (fun i => (z i).grid) = (fun i => (z i).short.grid) :=
    funext fun i => same_table (z i).C (z i).hd (z i).main (z i).y
  rw [e]
  exact h (fun i => (z i).short) ⟨w.degree,w.scale,w.data,w.survey,w.left,w.right,w.weight⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
