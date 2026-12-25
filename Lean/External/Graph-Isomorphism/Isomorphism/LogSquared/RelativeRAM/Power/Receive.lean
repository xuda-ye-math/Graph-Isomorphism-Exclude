module

public import Isomorphism.LogSquared.RelativeRAM.Power.Write
public import Isomorphism.LogSquared.ProjectionRAM.Input

@[expose] public section

/-! # Recovering the entire restricted wreath coset before the diagonal operation -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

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

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
namespace Ready
variable {a : α → Crossing} (t : Ready Γ a)
include t

theorem decode (h : Word Γ (fun i => (a i).call.val.val.wireReply ((a i).x.X.f (a i).call))) :
    Word Γ (fun i => (a i).response) := by
  let r := fun i => (a i).raw
  let u := fun i => Blocks.number (a i).x.D.base (a i).q
  have hr : PermList Γ (fun i => (Wreath.kerGenerators (a i).q (a i).x.relations).map (u i)) := by
    let q := fun i => (a i).q
    let f := fun i (j : Fin (q i)) => (a i).x.relations.map fun g =>
      u i (Wreath.singleMap _ _ j g)
    have rows := GI.LogSquared.ProjectionRAM.letters (α := Σ i, Fin (q i))
      (fun j => (a j.1).x.D.base) (t.coord.size.liftFin q) (t.count.liftFin q)
      (fun j => (a j.1).x.relations) (t.coord.relations.liftFin q) Sigma.snd (Num.finIndex Γ q)
    apply Word.congr (Atom.Strong.collectFin (m := q) (n := fun i => (a i).cost) f t.count rows)
    intro i
    simp only [Wreath.kerGenerators,List.map_flatMap,List.map_map,Function.comp_def,f,q]
  have recv := restore_word u (fun i => (r i).onSource) (fun i => (a i).θ)
    (fun i => (r i).relations) (fun i => (a i).left) t.cost t.shape.degree
    (fun i => Wreath.numbered_injective (a i).q _ (a i).x.D.base.injective) (fun i => (r i).onSource_injective)
    (fun i => (a i).x.X.f (a i).call) t.letters t.left (t.coset _ t.left) h
    (fun i => Wreath.kerGenerators (a i).q (a i).x.relations) hr
  exact recv

theorem play : Plays Γ (fun i => (a i).x.X.script (a i).call) (fun i => (a i).response) := by
  have q := (Word.bit Γ false).append (t.phys.measure.put.append t.write)
  have p := Plays.ask q (fun i => (a i).call.val.val.wireReply ((a i).x.X.f (a i).call))
  apply Plays.congr (p.finish (v := fun i => (a i).response) ?_)
    (fun i => (t.phys.exchange i (a i).call).symm) (fun _ => rfl)
  intro β g h
  exact (t.pull (Δ := Γ.reindex g) (e := g) ⟨id,fun _ _ => rfl⟩).decode h

end Ready

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
