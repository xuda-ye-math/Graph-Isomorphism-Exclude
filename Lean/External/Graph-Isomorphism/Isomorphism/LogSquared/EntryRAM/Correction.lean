module

public import Isomorphism.LogSquared.EntryRAM.Chief

@[expose] public section

/-! # Recovering each nonzero vector pair from the projective table -/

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

theorem paid_map {X Y : Type} (a : Sweep.Port) (c : ℕ) (p : a.Program X) (k : X → Y) :
    a.log (.charge c (p.bind fun y => .done (k y))) = a.log p ∧
    a.output (.charge c (p.bind fun y => .done (k y))) = k (a.output p) := by
  constructor
  · change a.log (p.bind fun y => .done (k y)) = _
    rw [a.log_bind]
    exact List.append_nil _
  · change (p.bind fun y => .done (k y)).run a.f = _
    rw [Query.run_bind]
    rfl

namespace SurveyJob
variable (z : SurveyJob e r) (main : GI.CFSG)

def field : PairStage where
  port := z.port
  p := z.x.parent.p
  s := Fintype.card z.x.parent.P
  P := z.x.parent.P
  N := z.child main
  x := Affine.Principal.zeroJob (z.child main)
  act := z.sub main
  view := z.b.view.child (z.Y main)
  work := _
  calls := _
  B := z.B main

variable (x : (z.child main).VectorPair)

abbrev charged := paid_map z.port (z.x.a.fee + (z.prepared main x).cost)
    (z.request main x).body (z.prepared main x).finish

theorem comparison_log :
    z.port.log ((z.B main).run x) = z.port.log (z.request main x).body :=
  (z.charged main x).1

theorem finish_eq : (z.prepared main x).finish =
    GI.Vector.Affine.Frame.Coordinate.finish (z.Y main).simple x := rfl

theorem comparison_out : z.port.output ((z.B main).run x) =
    GI.Vector.Affine.Frame.Coordinate.finish (z.Y main).simple x (z.raw main x) :=
  (z.charged main x).2.trans (congrFun (z.finish_eq main x) (z.raw main x))

end SurveyJob

namespace Known
variable {z : α → SurveyJob e r} (h : Known Γ z) (main : GI.CFSG) (f : Renders)
include h f

theorem comparison (x : ∀ i, ((z i).child main).VectorPair)
    (ha : Word Γ (fun i => ((z i).chart main).row (x i).source))
    (hb : Word Γ (fun i => ((z i).chart main).row (x i).target)) :
    Plays Γ (fun i => (z i).port.log (((z i).B main).run (x i)))
      (fun i => Solvable.reply ((z i).sub main) ((z i).port.output (((z i).B main).run (x i)))) := by
  have a := h.request main f x ha hb
  apply Plays.congr (a.finish ?_) (fun i => ((z i).comparison_log main (x i)).symm)
    (fun i => congrArg (Solvable.reply ((z i).sub main)) ((z i).comparison_out main (x i)).symm)
  intro β g hw
  have k := h.reindex g
  exact Affine.Scalar.finish (k.record main).child
    (fun i => (z (g i)).b.view.child ((z (g i)).Y main))
    (fun i => ((z (g i)).Y main).simple) (fun i => x (g i))
    (ha.reindex g) (hb.reindex g) (fun i => (z (g i)).raw main (x (g i))) hw
    (fun i => (z (g i)).projective main (x (g i))) (fun i => ((z (g i)).good main (x (g i))).2)

theorem pairs : PairData Γ (fun i => (z i).field main) := by
  refine ⟨(h.record main).child,fun i => (z i).x.a.valid,?_⟩
  intro β Δ g inc x ha hb
  exact (h.pull inc).comparison main f x ha hb

end Known

end GI.LogSquared.Wide.Wire.RelativeEntry
end
