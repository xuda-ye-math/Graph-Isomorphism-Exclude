module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Interface
public import Isomorphism.First.Quartic.Ordinary.RowSource.Top

@[expose] public section

/-!
# Inserting the affine section into the physical dialogue

The affine section consumes only replies addressed to it. A blocked
request acquires the two physical routing bits. A completed return
keeps its result frame and the unused suffix unchanged.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.Large.Linear

variable {k b : ℕ} {A : Solver k} {ha : Priced A b}

def request (x : Input) (f : Answers x k) (q : Job x k) : Bits × Bits :=
  let p := Jobs.affinePacket x.m q
  (Arm.active.wrap p.input,p.reply (f q))

private theorem tape_eq (x : Input) (f : Answers x k) (l : List (Job x k)) :
    OrdinaryRAM.tape (l.map (request x f)) = tape x f l := by
  rw [OrdinaryRAM.tape,List.flatMap_map]
  rfl

private theorem tag (x : Input) (f : Answers x k) (l : List (Job x k)) (out : Bits) :
    let v := event out (questions x l)
    (if v.headD false then true :: true :: v else v) = event out (l.map (request x f)) := by
  cases l <;> rfl

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

theorem toStage (replay : Replay A ha) (hx : Given Γ x)
    (scale : Num Γ (fun i => (Scales.mk (x i).d).W))
    (work : Num Γ (fun i => Timing.work (x i).d))
    (top : TopData Γ (fun i => (x i).F))
    (lower : Word Γ (fun i => ((x i).F.partSlice (some false)).generatorBits))
    (upper : Word Γ (fun i => (x i).F.leftover.generatorBits))
    (z : ∀ i, PairedAnswer (x i).j) (hz : Word Γ (fun i => (x i).answer (z i)))
    (valid : ∀ i, (x i).sample.t.Valid (x i).F.leftover (singlePairs (x i).j (x i).hd (z i)))
    (short : ∀ i, (x i).sample.t.ShortList (singlePairs (x i).j (x i).hd (z i)))
    (f : ∀ i, Answers (x i) k)
    (good : ∀ i, Good (x i) (f i) ((tree A ha (x i) (z i)).requests (f i))) :
    Plays Γ (fun i => ((tree A ha (x i) (z i)).requests (f i)).map (request (x i) (f i)))
      (fun i => (x i).sample.pairs ((tree A ha (x i) (z i)).run (f i))) := by
  intro β g w v c visited hw
  choose pre rem tail eq stop stored output using fun i =>
    Served.decode (X := Job (x (g i)) k) (f := request (x (g i)) (f (g i)))
      (xs := (tree A ha (x (g i)) (z (g i))).requests (f (g i))) (visited i)
  have seen : Word (Γ.reindex g) (fun i => tape (x (g i)) (f (g i)) (pre i) ++ tail i) :=
    hw.congr fun i => (stored i).trans (congrArg (· ++ tail i) (tape_eq _ _ _))
  have result := replay (fun i => x (g i)) (fun i => z (g i)) (fun i => f (g i))
    pre rem tail (hx.reindex g) (scale.reindex g) (work.reindex g)
    (top.degree.reindex g) (top.generators.reindex g)
    (lower.reindex g) (upper.reindex g) (hz.reindex g)
    (fun i => valid (g i)) (fun i => short (g i)) (fun i => good (g i)) eq stop seen
  apply (result.iteTop ((Word.bit _ true).append ((Word.bit _ true).append result)) result).congr
  intro i
  exact (tag (x (g i)) (f (g i)) (rem i) _).trans (output i _).symm

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
