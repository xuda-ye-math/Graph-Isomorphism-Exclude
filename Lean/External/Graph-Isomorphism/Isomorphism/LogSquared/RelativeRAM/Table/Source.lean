module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Board
public import Isomorphism.LogSquared.RelativeRAM.Table.Conjoin

@[expose] public section

/-! # Reading the uncompressed orbit from a table and center -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas}
    {t : ∀ i, Tables.Input (x i).A}

structure Source (Γ : Formula.Context α) (x : α → Atlas)
    (t : ∀ i, Tables.Input (x i).A) : Prop where
  packet : Word Γ (fun i => ((t i).packet (x i).E.base).encode)
  head : Head Γ x

namespace Source
variable (h : Source Γ x t)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Source Δ (fun i => x (e i)) (fun i => t (e i)) :=
  ⟨h.packet.weaken inc,h.head.pull inc⟩

theorem rows : Num Γ (fun i => (t i).rows) :=
  Restrict.rows_num (t := fun i => (t i).packet (x i).E.base) h.packet

theorem coordinates : Coordinates Γ (fun i => (x i).self) := by
  exact ⟨h.head⟩

theorem arena : Arena Γ (fun i => (x i).self) := by
  let p := fun i => (t i).packet (x i).E.base
  have hs := Restrict.degree_num (t := p) h.packet
  have cols : Scan.Batch Γ (fun i => (p i).body.1) := Restrict.columns_word (t := p) h.packet
  refine ⟨hs,?_⟩
  apply Word.congr (First.Direct.Extension.left hs h.rows cols)
  intro i
  change (Codec.permutation (x i).s).list.put
    (((x i).E.base.gens.map ((x i).E.base.action.prod (t i).action.toPerm)).map Prod.fst) = _
  rw [List.map_map]
  rfl

theorem initial (j : ∀ i, Fin (t i).rows) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (((t i).orbit (x i).E.base (j i)).packet (x i).E.base).encode) :=
  Restrict.Job.result_word (z := fun i => Restrict.Job.ofInput (x i).E.base (t i) (j i))
    false (hj.put.append h.packet)

end Source

end GI.LogSquared.Wide.Wire.RelativeRun
end
