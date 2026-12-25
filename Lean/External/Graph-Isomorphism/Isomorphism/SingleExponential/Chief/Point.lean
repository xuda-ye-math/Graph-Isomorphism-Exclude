module

public import GIReduce.Bound.Enumeration.Source.Active
public import GIReduce.Table.SingleExponential.Cells
public import GITheory.Bound.SingleExponential.Scale
public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Actual
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Rendered
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Survey
public import GIMachine.Quartic.Affine.Principal.Record
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Chief

@[expose] public section

/-!
# Physical inputs to a single-exponential chart

The ordered grid is common to the direct and relative calls. Only the
direct caller supplies a bound on the whole group, when converting the
displayed grid to its own request packet.
-/

noncomputable section

variable {cellPower : ℕ} [GI.SingleExponential.Cells cellPower]

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate

structure Point (d : ℕ) where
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

attribute [instance] Point.prime Point.fin Point.eq

namespace Point

variable {d : ℕ} (z : Point d)

abbrev table := z.C.singleExponentialPlan z.hd z.main
abbrev engine := z.C.singleExponentialTable z.hd z.main
abbrev grid := z.engine.input z.y
abbrev job := Affine.Principal.zeroJob z.M
abbrev left := Elimination.row z.M.coords.tests z.y.source
abbrev right := Elimination.row z.M.coords.tests z.y.target

end Point

structure Shown {α : Type} (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i)) : Prop where
  degree : Num Γ d
  scale : Num Γ (fun i => GI.SingleExponential.workScale (d i))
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

theorem Shown.pull (w : Shown Γ z) {β : Type} {Δ : Context β} (e : β → α)
    (a : Γ.Key → Δ.Key) (he : ∀ k b, Δ.val (a k) b = Γ.val k (e b)) :
    Shown Δ (fun b => z (e b)) :=
  ⟨w.degree.pull e a he,w.scale.pull e a he,w.data.pull e a he,w.survey.pull e a he,
    w.left.pull e a he,w.right.pull e a he,by
      obtain ⟨n,hn,h⟩ := w.weight
      exact ⟨fun i => n (e i),hn.pull e a he,fun i => h (e i)⟩⟩

theorem Shown.reindex (w : Shown Γ z) {β : Type} (e : β → α) :
    Shown (Γ.reindex e) (fun b => z (e b)) :=
  w.pull e id (fun _ _ => rfl)

/-- The input chart must be generated with the actual numbering and cell words. -/
def Renders : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, Point (d i)),
    Shown Γ z → Rendered Γ (fun i => (z i).u) (fun i => (z i).M.gens) (fun i => (z i).grid)

theorem Shown.packet (w : Shown Γ z) (render : Renders)
    (hg : ∀ i, GammaHat (d i) (z i).M.G) :
    Word Γ (fun i => ((z i).grid.packet ((z i).M.available (hg i))).encode) :=
  ((render z w).display w.data.degree w.data.perms).congr fun i =>
    congrArg Tables.Packet.encode (display_eq (z i).view (hg i) _)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
