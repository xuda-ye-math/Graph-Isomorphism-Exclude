module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.PairOwners
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.PairColumns

@[expose] public section

/-!
# Ordinary dispatch on the doubled cover

Both sides of the test are encoded by the same pair entrance.
The returned list is projected back by the inverse numbering.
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

namespace Pairing

variable (t : Pairing)

variable (hd : 5 ≤ t.x.d) (hm : t.x.L.Masked) (he : t.x.C.EmptyClip) (p : t.TestPair)

def job : Callback.FrameJob where
  d := t.x.d
  hd := hd
  measure := t.x.measure
  n := t.x.n + t.x.n
  s := t.x.s
  H := t.H
  Q := t.x.Q
  I := t.x.I ⊕ t.x.I
  C := t.C
  B := t.B
  gen := t.gen
  N := t.N
  L := t.L
  mask := t.mask hm he
  G := Double.Fiber t.x.π
  K := fun j => t.x.K (Double.idx j)
  q := GeneralPair.denote t.x.q t.x.π
  π := Double.top t.x.π
  e := Double.coordinates t.x.π t.x.e
  cut := t.cut
  geometry := t.geometry
  gamma := t.gamma
  z := t.test p

def Answers (l : Script) (b : Option t.Pair) : Prop :=
  ∃ r, (t.job hd hm he p).Answers l r ∧ b = r.map (GeneratorCoset.project t.read)

theorem full : GeneralCenters.Ready t.x.q t.Z t.x.C.residual p → True →
    listGroup t.N ≤ listGroup (t.test p).right.generators :=
  fun h _ => GeneralCenters.packed_full t.x.q t.Z t.x.C t.W t.hw t.x.C.residual p h

theorem account {w k : ℕ} (hw : t.x.L.Bounded w t.x.s)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : t.x.I → ℕ} (adm : ∀ i, Admissible (t.x.K i) (v i)) (pos : 1 ≤ total v) :
    let F := (t.job hd hm he p).F
    F.taskMass ≤ GI.CFSG.Scale.ledger * total v ∧ Mixed.Edge t.x.d (Mixed.factor t.x.d k)
      (state t.x.K v t.x.Q w t.x.n t.x.s) (Mixed.ordinary F) := by
  have iden := GeneralPair.denominator t.x.q t.x.C t.x.π t.x.e t.E t.hw t.x.C.residual t.hN
  have width := GeneralPair.width t.x.q t.x.C t.x.π t.x.cut.top t.hw t.x.L t.x.geometry.action hw
  exact GeneralCenters.account t.E t.accepted models adm t.cut iden t.B t.gen t.gamma
    (t.test p) t.L t.geometry width est pos (A := Mixed.factor t.x.d k)

namespace Input

section
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]
variable {α β : Type} {Γ : Formula.Context α} {t : α → Pairing} (h : Input Γ t)

include h

variable (hd : ∀ i, 5 ≤ (t i).x.d) (hm : ∀ i, (t i).x.L.Masked)
    (he : ∀ i, (t i).x.C.EmptyClip) (p : ∀ i, (t i).TestPair)
    (left : Word Γ (fun i => coset (t i).square (p i).left))
    (right : Word Γ (fun i => coset (t i).square (p i).right))

include left right

theorem presentation :
    Callback.Presentation Γ (fun i => (t i).job (hd i) (hm i) (he i) (p i)) :=
  ⟨h.chart.degree,h.chart.work,h.chart.data.measure,h.degree,h.chart.data.topDegree,
    h.key,h.cover,h.top,h.roots,h.residual,
    h.encode (fun i => (p i).left) left,h.encode (fun i => (p i).right) right⟩

end

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]
variable {α β : Type} {Γ : Formula.Context α} {t : α → Pairing} (h : Input Γ t)

include h

variable (hd : ∀ i, 5 ≤ (t i).x.d) (hm : ∀ i, (t i).x.L.Masked)
    (he : ∀ i, (t i).x.C.EmptyClip) (p : ∀ i, (t i).TestPair)
    (left : Word Γ (fun i => coset (t i).square (p i).left))
    (right : Word Γ (fun i => coset (t i).square (p i).right))

include left right

theorem run (W : Traversal) (l : α → Script) (b : ∀ i, Option (t i).Pair)
    (ans : ∀ i, (t i).Answers (hd i) (hm i) (he i) (p i) (l i) (b i)) :
    Plays Γ l (fun i => reply (t i).square (b i)) := by
  choose r solved hb using ans
  have hw := (h.presentation hd hm he p left right).run W l r solved
  exact hw.congr (fun _ => rfl) (fun i =>
    ((t i).restore_eq (r i)).trans (congrArg (reply (t i).square) (hb i).symm))

end Input

end Pairing

end GI.Quartic.Large.Linear.Jobs.AttachRAM
