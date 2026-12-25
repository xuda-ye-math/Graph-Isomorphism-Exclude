module

public import Isomorphism.LogSquared.LeafRAM.Channel

@[expose] public section

/-! # Recovering the compact questions with no hidden subgroup data -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

namespace Session
variable {x : α → Session k}

theorem ports (h : ChartData Γ (fun i => (x i).t.x.chart main c pol)) :
    Lifted.Ports Γ (fun i => (x i).channel main c pol) := by
  intro β Δ e addr he w _ word
  have g := h.data.pull e addr he
  let r := fun i => (x (e i)).small main c pol (w i)
  let a := fun i => (r i).internal
  have sent : Word Δ (fun i => (r i).encode) :=
    Rebase.hintQuestion (fun i => (x (e i)).t.number) (fun i => (x (e i)).t.hint)
      (fun i => (w i).val) (fun i => (w i).small) g.perms
      (PermList.empty (fun i => (x (e i)).t.x.s))
      (PermList.empty (fun i => (x (e i)).t.x.s)) word
  have packet : Word Δ (fun i => (a i).payload.encode) :=
    (First.FourLists.fields _ (ShortRead.raw_word (r := r) sent)).congr
      fun i => congrArg Payload.encode (Short.raw_compressed (r i))
  have p := Plays.ask packet (fun i => (a i).encodeReply ((x (e i)).f (a i)))
  apply p.finish
  intro γ t answer
  have raw := answer.congr fun i => ((r (t i)).extract_wire _).symm
  exact Rebase.hintResponse (fun i => (x (e (t i))).t.number) (fun i => (x (e (t i))).t.hint)
    (fun i => (w (t i)).val) (fun i => (w (t i)).small)
    (fun i => (r (t i)).extract ((x (e (t i))).f _))
    (fun i => (r (t i)).extract_good _ ((x (e (t i))).ok _))
    (sent.reindex t) raw

end Session

end GI.LogSquared.Wide.Wire.LeafPlay
end
