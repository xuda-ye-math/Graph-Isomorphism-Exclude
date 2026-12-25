module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Data
public import Isomorphism.First.Quartic.Ordinary.Layers.Engine

@[expose] public section

/-!
# The next event of the late affine dialogue

The input keeps the original pair, a chronological prefix of service
replies and, when all local replies are present, the remainder of the
outer tape. The result is the next request or the framed final pair.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {k b : ℕ} (A : Solver k) (ha : Priced A b)

def tree (x : Input) (z : PairedAnswer x.j) :=
  x.F.abelianPairs x.ht x.hd (A x.d x.hd) (ha x.d x.hd) (singlePairs x.j x.hd z)

def Replay : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Input)
    (z : ∀ i, PairedAnswer (x i).j) (f : ∀ i, Answers (x i) k)
    (pre rem : ∀ i, List (Job (x i) k)) (tail : α → Bits),
    Given Γ x →
    Num Γ (fun i => (Scales.mk (x i).d).W) →
    Num Γ (fun i => Timing.work (x i).d) →
    Num Γ (fun i => (x i).F.degree) →
    First.Image.PermList Γ (fun i => (x i).j.cover.generators.map (x i).F.top) →
    Word Γ (fun i => ((x i).F.partSlice (some false)).generatorBits) →
    Word Γ (fun i => (x i).F.leftover.generatorBits) →
    Word Γ (fun i => (x i).answer (z i)) →
    (∀ i, (x i).sample.t.Valid (x i).F.leftover (singlePairs (x i).j (x i).hd (z i))) →
    (∀ i, (x i).sample.t.ShortList (singlePairs (x i).j (x i).hd (z i))) →
    (∀ i, Good (x i) (f i) ((tree A ha (x i) (z i)).requests (f i))) →
    (∀ i, pre i ++ rem i = (tree A ha (x i) (z i)).requests (f i)) →
    (∀ i, rem i ≠ [] → tail i = []) →
    Word Γ (fun i => tape (x i) (f i) (pre i) ++ tail i) →
    Word Γ (fun i => event
      (Driver.frame ((x i).sample.pairs ((tree A ha (x i) (z i)).run (f i))) ++ tail i)
      (questions (x i) (rem i)))

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
