module

public import Isomorphism.LogSquared.RecoveryRAM.Transfer

@[expose] public section

/-! # Extensional agreement of two presentations of a single pair job -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

structure Copy (b z : PairStage) where
  f : z.N.VectorPair → b.N.VectorPair
  left : ∀ q : z.N.VectorPair, z.row q.source = b.row (f q).source
  right : ∀ q : z.N.VectorPair, z.row q.target = b.row (f q).target
  log : ∀ q, b.port.log (b.B.run (f q)) = z.port.log (z.B.run q)
  out : ∀ q, b.reply (b.port.output (b.B.run (f q))) = z.reply (z.port.output (z.B.run q))

theorem copied {b z : α → PairStage} (h : Runs Γ b) (k : ∀ i, Copy (b i) (z i)) :
    Runs Γ z :=
  transfer h (fun i => (k i).f) (fun i => (k i).left) (fun i => (k i).right)
    (fun i => (k i).log) (fun i => (k i).out)

set_option maxHeartbeats 25000 in
def Link.copy {z : ProjectedPlay.Route} {a : Link z} (h : a.Matches) :
    Copy a.board.parent z.stage where
  f q := q
  left _ := rfl
  right _ := rfl
  log := Link.log_eq h
  out := Link.out_eq h

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
