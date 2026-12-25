module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Encode

@[expose] public section

/-! # Restoring the numbered wreath output on the valid limited channel -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Sent
variable {a : α → Channel} (t : Sent Γ a)
include t

theorem decode (h : Word Γ (fun i => (a i).call.val.val.wireReply ((a i).X.f (a i).call))) :
    Word Γ (fun i => (a i).response) := by
  let r := fun i => (a i).raw
  let u := fun i => Blocks.number (a i).R (a i).w.q
  let y := fun i => OneSided.recover (a i).data (a i).w.right (a i).w.left
    (a i).w.positive (a i).bound (a i).R ((a i).X.f (a i).call)
  have recv := back_word u (fun i => (r i).onSource) (fun i => (a i).θ)
    (fun i => (r i).relations) (fun i => (a i).w.right) t.cost t.shape.degree
    (fun i => ((a i).w.group (a i).R).injective) (fun i => (r i).onSource_injective)
    (fun i => (a i).X.f (a i).call) t.letters t.right (t.coset _ t.right) h
  apply (GI.Quartic.TableRAM.shrinkWord (fun i => (a i).w.group (a i).R) y t.cost recv).congr
  intro i
  unfold Channel.response Channel.read OneSided.decode
  rw [Wide.Room.limitReply_eq _ _ (t.phys.valid i (a i).call)]
  rfl

theorem play : Plays Γ (fun i => (a i).step) (fun i => (a i).response) := by
  have q := (Word.bit Γ false).append (t.phys.measure.put.append t.write)
  have p := Plays.ask q (fun i => (a i).call.val.val.wireReply ((a i).X.f (a i).call))
  apply Plays.congr (p.finish (v := fun i => (a i).response) ?_)
    (fun i => (t.phys.exchange i (a i).call).symm) (fun _ => rfl)
  intro β g h
  exact (t.pull (Δ := Γ.reindex g) (e := g) ⟨id,fun _ _ => rfl⟩).decode h

end Sent

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
