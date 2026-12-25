module

public import Isomorphism.LogSquared.JointRAM.Encode

@[expose] public section

/-! # Restoring the numbered wreath output on the valid limited channel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Sent
variable {a : α → Channel} (t : Sent Γ a)
include t

theorem valid (i : α) : (a i).w.Good (s := (a i).s) (a i).read :=
  SplitFrame.decode_good (a i).h (a i).w (a i).bound _ (t.phys.valid _ _)

theorem decode (h : Word Γ (fun i => (a i).call.val.val.wireReply ((a i).X.f (a i).call))) :
    Word Γ (fun i => (a i).response) := by
  let r := fun i => (a i).raw
  let u := fun i => Blocks.number (a i).R (a i).w.q
  let y := fun i => (a i).data.receive (a i).w.left (a i).w.right (a i).w.positive
    ((a i).bound.trans (a i).h.limit) (a i).R [] ((a i).X.f (a i).call)
  have hr : PermList Γ (fun i => (Wreath.kerGenerators (a i).w.q ([] : List (a i).G)).map (u i)) := by
    apply Word.congr (PermList.empty (fun i => (a i).cost))
    intro i
    dsimp only
    have hzero := Wreath.kerGenerators_length (a i).w.q ([] : List (a i).G)
    rw [List.eq_nil_of_length_eq_zero (by simpa using hzero :
      (Wreath.kerGenerators (a i).w.q ([] : List (a i).G)).length = 0)]
    rfl
  have recv := restore_word u (fun i => (r i).onSource) (fun i => (a i).θ)
    (fun i => (r i).relations) (fun i => (a i).w.left) t.cost t.shape.degree
    (fun i => ((a i).w.group (a i).R).injective) (fun i => (r i).onSource_injective)
    (fun i => (a i).X.f (a i).call) t.letters t.left (t.coset _ t.left) h
    (fun i => Wreath.kerGenerators (a i).w.q ([] : List (a i).G)) hr
  apply (GI.Quartic.TableRAM.shrinkWord (fun i => (a i).w.group (a i).R) y t.cost recv).congr
  intro i
  unfold Channel.response Channel.read SplitFrame.decode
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

end GI.LogSquared.Wide.Wire.JointPlay
end
