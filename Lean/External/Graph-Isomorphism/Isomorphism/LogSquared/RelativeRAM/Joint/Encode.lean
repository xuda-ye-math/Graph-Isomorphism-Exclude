module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Transport

@[expose] public section

/-! # Writing the short split request in physical format -/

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
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase (hintList)
namespace Sent
variable {a : α → Channel} (t : Sent Γ a)
include t

theorem letters : PermList Γ (fun i => (a i).raw.relations.map (a i).raw.onSource) :=
  top_relations t.shape (hintList (fun i => (a i).z.x.R) (fun i => (a i).z.x.T.relations)
    t.visible.data.size t.visible.data.origin.coords.head.rels)

theorem operand (c : ∀ i, GeneratorCoset (a i).w.Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).raw.onSource ((a i).data.operand (c i))) := by
  apply close_word (fun i => (a i).raw.onSource) (fun i => (a i).data.rels (a i).w.q)
    (fun i => (c i).project (a i).θ) t.shape.degree t.letters
  apply (t.coset c hc).congr
  intro i
  simp only [Channel.joint,Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

theorem unpacked : Word Γ (fun i => (a i).raw.encode) := by
  let R := fun i => (a i).z.x.R
  have h := t.visible.data.origin.coords.head
  exact GI.Quartic.TableRAM.encode t.shape
    (hintList R (fun i => (R i).gens) h.size h.gens)
    (hintList R (fun i => (a i).z.x.T.relations) h.size h.rels)
    (hintList R (fun i => (a i).z.x.T.lifts) h.size h.lifts)
    t.visible.reduced (t.operand _ t.right) (t.operand _ t.left)

theorem write : Word Γ (fun i => (a i).call.val.val.encode) :=
  packed_word (u := fun i => (a i).raw) t.unpacked

end Sent

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
