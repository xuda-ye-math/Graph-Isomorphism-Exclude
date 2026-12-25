module

public import Isomorphism.LogSquared.EntryRAM.Grid

@[expose] public section

/-! # Passing the induced table back to the same visible table service -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Induced

namespace Known
variable {b : α → SurveyJob e r} (h : Known Γ b) (main : GI.CFSG)
include h

theorem permuted :
    PermList Γ (fun i => (b i).M.gens.map ((b i).Y main).outer.toPerm) := by
  let l := fun i => (b i).M.gens
  let n := fun i => (l i).length
  have g := Atom.Probe.entries (l := l) (f := fun i => (b i).act) h.data.perms h.data.degree
  apply Atom.Probe.mapTables (l := l) (fun i => ((b i).Y main).outer.toPerm)
    (Atom.Probe.count (l := l) (f := fun i => (b i).act) h.data.perms)
  exact outer (h.data.liftFin n) (fun z => (b z.1).b.view)
    ((h.record main).pull Sigma.fst some (fun _ _ => rfl)) (fun z => (l z.1).get z.2) g

theorem packet (q : ∀ i, (b i).M.VectorPair)
    (hw : Word Γ (fun i => Batch.packed (fun a => Batch.packed ((b i).entry main (q i) a)))) :
    Word Γ (fun i => (((b i).table main (q i)).packet (TerminalEntry.scope (b i).b.i).raw).encode) := by
  let T := fun i => (TerminalEntry.scope (b i).b.i).raw
  have cols := First.Direct.Extension.paired (fun i => (b i).M.gens) (fun i => (b i).act)
    (fun i => ((b i).Y main).outer.toPerm) h.data.degree (h.length main) h.data.perms (h.permuted main)
  refine RelativeRun.packet_columns T (fun i => ((b i).Y main).outer)
    (fun i => ((b i).Y main).entries ((b i).sheet main (q i))) h.data.degree (h.length main) cols ?_
  exact hw.congr fun i => Batch.packed_grid (T i) (((b i).Y main).entries ((b i).sheet main (q i)))

end Known

end GI.LogSquared.Wide.Wire.RelativeEntry
end
