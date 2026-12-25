module

public import Isomorphism.LogSquared.PowerRAM.Write

@[expose] public section

/-! # Recovering the entire restricted wreath coset before the diagonal operation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.PowerPlay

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

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
namespace Ready
variable {a : α → Crossing} (t : Ready Γ a)
include t

theorem decode (h : Word Γ (fun i => (a i).call.val.val.wireReply ((a i).x.X.f (a i).call))) :
    Word Γ (fun i => (a i).response) := by
  let r := fun i => (a i).raw
  let u := fun i => Blocks.number (a i).x.D.base (a i).q
  have hr : PermList Γ (fun i => (Wreath.kerGenerators (a i).q ([] : List (a i).x.H)).map (u i)) := by
    apply Word.congr (PermList.empty (fun i => (a i).cost))
    intro i
    dsimp only
    have hzero := Wreath.kerGenerators_length (a i).q ([] : List (a i).x.H)
    rw [List.eq_nil_of_length_eq_zero (by simpa using hzero :
      (Wreath.kerGenerators (a i).q ([] : List (a i).x.H)).length = 0)]
    rfl
  have recv := restore_word u (fun i => (r i).onSource) (fun i => (a i).θ)
    (fun i => (r i).relations) (fun i => (a i).left) t.cost t.shape.degree
    (fun i => Wreath.numbered_injective (a i).q _ (a i).x.D.base.injective) (fun i => (r i).onSource_injective)
    (fun i => (a i).x.X.f (a i).call) t.letters t.left (t.coset _ t.left) h
    (fun i => Wreath.kerGenerators (a i).q ([] : List (a i).x.H)) hr
  exact recv

theorem play : Plays Γ (fun i => (a i).x.X.script (a i).call) (fun i => (a i).response) := by
  have q := (Word.bit Γ false).append (t.phys.measure.put.append t.write)
  have p := Plays.ask q (fun i => (a i).call.val.val.wireReply ((a i).x.X.f (a i).call))
  apply Plays.congr (p.finish (v := fun i => (a i).response) ?_)
    (fun i => (t.phys.exchange i (a i).call).symm) (fun _ => rfl)
  intro β g h
  exact (t.pull (Δ := Γ.reindex g) (e := g) ⟨id,fun _ _ => rfl⟩).decode h

end Ready

end GI.LogSquared.Wide.Wire.PowerPlay
end
