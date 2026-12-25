module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Data

@[expose] public section

/-!
# One ordinary leaf on the chronological reply tape

The affine packet describes the current task. The ordered points are
unchanged throughout the two affine descendants. Unused replies are
preserved in the suffix when the leaf completes.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k : ℕ}

abbrev Leaf (v : Site) (k : ℕ) :=
  GI.Vector.Affine.Large.Leaf v.e.frame k (v.x.j.single v.x.hd).measure

def result (v : Site) (q : Leaf v k) (f : Answers v.x k) :=
  Jobs.vectorReply q.frame ((v.leaf q).run f)

def Replay (k : ℕ) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (v : α → Site)
    (q : ∀ i, Leaf (v i) k) (f : ∀ i, Answers (v i).x k)
    (pre rem : ∀ i, List (Job (v i).x k)) (tail : α → Bits), Visible Γ v →
    Word Γ (fun i => First.Quartic.Inflation.Affine.packet (Jobs.cover (q i).frame) (q i).job) →
    (∀ i, (q i).frame.points = (v i).e.frame.points) →
    (∀ i, Good (v i).x (f i) (((v i).leaf (q i)).requests (f i))) →
    (∀ i, pre i ++ rem i = ((v i).leaf (q i)).requests (f i)) →
    (∀ i, rem i ≠ [] → tail i = []) →
    Word Γ (fun i => tape (v i).x (f i) (pre i) ++ tail i) →
    Word Γ (fun i => event (Driver.frame (result (v i) (q i) (f i)) ++ tail i)
      (questions (v i).x (rem i)))

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
