module

public import Isomorphism.LogSquared.RelativeRAM.Series.Accounting

@[expose] public section

/-! # Reading the two endpoint lists and the current row action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

structure Read {x : α → Fiber} (Γ : Formula.Context α) (v : ∀ i, Section (x i)) : Prop where
  packet : Word Γ (fun i => (v i).node.table.encode)
  low : PermList Γ (fun i => (v i).K.lower.map (x i).D.base.action)
  high : PermList Γ (fun i => (v i).K.upper.map (x i).D.base.action)
  rest : Word Γ (fun i => (v i).remainder)

variable {x : α → Fiber} {v : ∀ i, Section (x i)}

theorem read (hw : Word Γ (fun i => (v i).node.input)) : Read Γ v := by
  have a := Fields.split (w := fun i => (v i).node.series)
    (tail := fun i => (v i).node.table.encode) hw
  have b := Fields.split (a.1.congr fun i => (v i).series)
  have c := Fields.split b.2
  exact ⟨a.2,b.1,c.1,c.2⟩

namespace Read
variable (h : Read Γ v)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (fun i => v (e i)) :=
  ⟨h.packet.weaken inc,Word.weaken h.low inc,Word.weaken h.high inc,h.rest.weaken inc⟩

theorem scope : Arena Γ x :=
  original (fun i => (v i).ρ) (fun i => (v i).M) h.packet

theorem rows : Num Γ (fun i => (v i).n) :=
  Restrict.rows_num (t := fun i => (v i).node.table) h.packet

theorem columns : Scan.Batch Γ (fun i => (x i).D.base.gens.map
    ((x i).D.base.action.prod (v i).ρ.toPerm)) :=
  Restrict.columns_word (t := fun i => (v i).node.table) h.packet

theorem paired (l : ∀ i, List (x i).H)
    (hl : PermList Γ (fun i => (l i).map (x i).D.base.action)) :
    Scan.Batch Γ (fun i => (l i).map ((x i).D.base.action.prod (v i).ρ.toPerm)) :=
  TablesRun.action_on (fun i => (x i).D.base) (fun i => (v i).ρ) l h.scope.degree h.rows h.columns hl

end Read

end GI.LogSquared.Wide.Wire.RelativeCascade
end
