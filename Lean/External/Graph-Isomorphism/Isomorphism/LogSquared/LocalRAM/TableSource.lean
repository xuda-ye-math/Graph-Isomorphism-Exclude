module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Board
public import Isomorphism.LogSquared.LocalRAM.TableConjoin

@[expose] public section

/-! # Reading the uncompressed orbit from a table and center -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas}
    {t : ∀ i, Tables.Input (x i).G}

structure Source (Γ : Formula.Context α) (x : α → Atlas)
    (t : ∀ i, Tables.Input (x i).G) : Prop where
  packet : Word Γ (fun i => ((t i).packet (x i).R).encode)
  split : TableLocal.Given Γ (fun i => (x i).R) (fun i => (x i).S)

namespace Source
variable (h : Source Γ x t)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Source Δ (fun i => x (e i)) (fun i => t (e i)) :=
  ⟨h.packet.weaken inc,h.split.pull e inc.port inc.value⟩

theorem rows : Num Γ (fun i => (t i).rows) :=
  Restrict.rows_num (t := fun i => (t i).packet (x i).R) h.packet

theorem coordinates : Coordinates Γ (fun i => (x i).self) := by
  let p := fun i => (t i).packet (x i).R
  have hs := Restrict.degree_num (t := p) h.packet
  have cols : Scan.Batch Γ (fun i => (p i).body.1) := Restrict.columns_word (t := p) h.packet
  refine ⟨hs,?_,h.split⟩
  apply Word.congr (First.Direct.Extension.left hs h.rows cols)
  intro i
  change (Codec.permutation (x i).s).list.put
    (((x i).R.gens.map ((x i).R.action.prod (t i).action.toPerm)).map Prod.fst) = _
  rw [List.map_map]
  rfl

theorem arena : Arena Γ (fun i => (x i).self) := by
  have v := h.coordinates
  refine ⟨v.size,?_⟩
  apply Word.congr (v.gens.compressed v.size)
  exact fun i => congrArg (Codec.permutation _).list.put (Fibers.compress_map (x i).R (x i).R.gens).symm

theorem initial (j : ∀ i, Fin (t i).rows) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (((t i).orbit (x i).R (j i)).packet (x i).R).encode) :=
  Restrict.Job.result_word (z := fun i => Restrict.Job.ofInput (x i).R (t i) (j i))
    false (hj.put.append h.packet)

end Source

end GI.LogSquared.Wide.Wire.TablesRun
end
