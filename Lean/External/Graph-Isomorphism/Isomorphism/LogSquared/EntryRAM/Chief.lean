module

public import Isomorphism.LogSquared.EntryRAM.Survey

@[expose] public section

/-! # Reading all entries of the actual chief table -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.Bound GI.Faithful.Ordinary.Frame.Mixed GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ProjectedPlay (PairStage PairData Runs)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.FiniteAlgebra.Transport
open GI.LogSquared.CentralRAM
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (Recorded)

namespace SurveyJob
variable (z : SurveyJob e r) (main : GI.CFSG)

def chart : ChiefJob where
  d := z.x.d
  p := z.x.parent.p
  s := Fintype.card z.x.parent.P
  P := z.x.parent.P
  N := z.child main
  act := z.sub main
  view := z.b.view.child (z.Y main)
  D := (z.Z main).series
  main := main
  covers := z.covers
  polar := z.polar
  size := z.n^12
  dimension := (z.restricted main).dimension.trans
    (Nat.pow_le_pow_right (by have := (z.restricted main).large; omega) (by decide : 6 ≤ 12))
  slots := Top.RelativeLeaf.sourced_slots (z.Z main).series main (z.sources main)
    (Nat.le_self_pow (by decide : 12 ≠ 0) _)

variable (x : (z.child main).VectorPair)

abbrev prepared := Top.RelativeLeaf.prepare (z.x.y.problem.denote.comp (z.i main).into)
  (z.i main).fixed (z.Z main).series z.covers main z.polar (z.restricted main) (z.sources main) x

theorem same : (z.prepared main x).input = (z.chart main).input x := rfl

abbrev request := z.p.tables main (z.i main) (z.restricted main) (z.prepared main x).input
    (z.prepared main x).visible ((z.prepared main x).small.trans z.room)

abbrev raw := z.port.output (z.request main x).body

theorem good : ((z.chart main).input x).Good (Fintype.card z.x.parent.P) (z.raw main x) :=
  (z.request main x).exact z.x.a.f (z.x.a.checks _)

theorem projective : answers (z.raw main x) ⊆
    (z.child main).projectiveSet x.source x.target :=
  Table.projective (z.chart main) x _ (z.good main x)

end SurveyJob

namespace Known
variable {z : α → SurveyJob e r} (h : Known Γ z) (main : GI.CFSG)
include h

theorem chart : ChartData Γ (fun i => (z i).chart main) :=
  ⟨h.supply.shown.degree,h.supply.shown.scale,Cap.fixed_power h.supply.size 12,
    (h.record main).child,Survey.readLedger main 0 h.scans⟩

variable (f : Renders) (x : ∀ i, ((z i).child main).VectorPair)
    (ha : Word Γ (fun i => ((z i).chart main).row (x i).source))
    (hb : Word Γ (fun i => ((z i).chart main).row (x i).target))
include f ha hb

theorem request :
    Plays Γ (fun i => (z i).port.log ((z i).request main (x i)).body)
      (fun i => Solvable.reply ((z i).sub main) ((z i).raw main (x i))) := by
  let y := fun i => (z i).chart main
  have a := h.chart main
  have w := (f y a x ha hb).display a.data.degree a.data.perms
  exact h.supply.table (fun i => (z i).p) (M := fun i => (z i).child main)
    (fun i => (z i).i main) (RelativeTuplePlay.cells main r)
    (fun i => (z i).restricted main) (fun i => ((z i).prepared main (x i)).input)
    (fun i => ((z i).prepared main (x i)).visible)
    (fun i => ((z i).prepared main (x i)).small.trans (z i).room) w

end Known

end GI.LogSquared.Wide.Wire.RelativeEntry
end
