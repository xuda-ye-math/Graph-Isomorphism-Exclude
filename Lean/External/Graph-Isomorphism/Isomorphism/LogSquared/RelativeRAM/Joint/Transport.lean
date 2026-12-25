module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Channel

@[expose] public section

/-! # Computing both actions at each wreath coordinate -/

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

theorem pair (g : ∀ i, (a i).w.Source)
    (hg : Scan.Table Γ (fun i => Blocks.number (a i).R (a i).w.q (g i))) :
    Scan.Table Γ (fun i => (a i).joint (g i)) := by
  let n := fun i => (a i).w.q
  have rows := GI.Quartic.TableRAM.rows (fun i => (a i).R) g t.size t.count hg
  let y := fun j : Σ i, Fin (n i) => (g j.1).base j.2
  have p := t.visible.data.size.liftFin n
  have l := t.visible.parsed.points.liftFin n
  have r := separate (fun j => (a j.1).z.enlarged.action (y j).1)
    (fun j => (a j.1).base.overBase.extra.group.subtype (y j).2)
    (p.add l) (Num.const _ 0) rows.base
  have e := separate (fun j => (a j.1).z.x.R.action (y j).1.1)
    (fun j => (a j.1).z.extra.group.subtype (y j).1.2) p l r.1
  exact t.shape.pair (z := fun i => (a i).θ (g i)) ⟨rows.outer,e.1⟩ ⟨rows.outer,e.2⟩

theorem coset (c : ∀ i, GeneratorCoset (a i).w.Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).joint (c i)) :=
  map_coset (fun i => Blocks.number (a i).R (a i).w.q) (fun i => (a i).joint) c t.cost
    (fun {_ _ _} inc => (t.pull inc).pair) hc

end Sent

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
