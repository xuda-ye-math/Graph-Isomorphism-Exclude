module

public import Isomorphism.LogSquared.RelativeRAM.Power.Crossing

@[expose] public section

/-! # Writing a possibly wide wreath through a faithful scope -/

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
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase (hintList)
namespace Ready
variable {a : α → Crossing} (t : Ready Γ a)
include t

theorem pair (g : ∀ i, (a i).Source)
    (hg : Scan.Table Γ (fun i => Blocks.number (a i).x.D.base (a i).q (g i))) :
    Scan.Table Γ (fun i => (a i).joint (g i)) := by
  let n := fun i => (a i).q
  have rows := GI.Quartic.TableRAM.rows (fun i => (a i).x.D.base) g t.coord.size t.count hg
  have p := rows.base
  have l := Scan.Table.identity ((Num.const Γ 0).liftFin n)
  exact t.shape.pair (z := fun i => (a i).θ (g i)) ⟨rows.outer,p⟩ ⟨rows.outer,l⟩

theorem coset (c : ∀ i, GeneratorCoset (a i).Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).joint (c i)) :=
  map_coset (fun i => Blocks.number (a i).x.D.base (a i).q) (fun i => (a i).joint) c t.cost
    (fun {_ _ _} inc => (t.pull inc).pair) hc

theorem letters : PermList Γ (fun i => (a i).raw.relations.map (a i).raw.onSource) :=
  top_relations t.shape (hintList (fun i => (a i).x.R) (fun i => (a i).x.T.relations)
    t.coord.size t.coord.head.rels)

theorem operand (c : ∀ i, GeneratorCoset (a i).Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).raw.onSource ((a i).x.data.operand (c i))) := by
  apply close_word (fun i => (a i).raw.onSource) (fun i => (a i).x.data.rels (a i).q)
    (fun i => (c i).project (a i).θ) t.shape.degree t.letters
  apply (t.coset c hc).congr
  intro i
  simp only [Crossing.joint,Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

theorem unpacked : Word Γ (fun i => (a i).raw.encode) := by
  let R := fun i => (a i).x.R
  have h := t.coord.head
  exact GI.Quartic.TableRAM.encode t.shape
    (hintList R (fun i => (R i).gens) h.size h.gens)
    (hintList R (fun i => (a i).x.T.relations) h.size h.rels)
    (hintList R (fun i => (a i).x.T.lifts) h.size h.lifts)
    (PermList.empty (fun _ => 0)) (t.operand _ t.left) (t.operand _ t.right)

theorem write : Word Γ (fun i => (a i).call.val.val.encode) :=
  packed_word (u := fun i => (a i).raw) t.unpacked

end Ready

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
