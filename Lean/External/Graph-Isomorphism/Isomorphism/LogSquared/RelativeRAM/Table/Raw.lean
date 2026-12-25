module

public import Isomorphism.LogSquared.RelativeRAM.Table.Solve
public import Isomorphism.LogSquared.RelativeRAM.Table.Columns

@[expose] public section

/-! # From an uncompressed subframe presentation to the relative table input -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun
open TablesRun (action_on)

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header packet rows_eq parent_header)

variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas}
    {t : ∀ i, Tables.Input (x i).A}

theorem Source.of_raw (h : Head Γ x)
    (w : Word Γ (fun i => ((t i).packet (x i).E.raw).encode)) : Source Γ x t := by
  let q := fun i => (t i).packet (x i).E.raw
  have n := Restrict.rows_num (t := q) w
  have cols := Restrict.columns_word (t := q) w
  have g : PermList Γ (fun i => (x i).E.gens.map (x i).E.raw.action) := by
    apply Word.congr (First.Direct.Extension.left h.size n cols)
    intro i
    change (Codec.permutation (x i).s).list.put
      (((x i).E.gens.map ((x i).E.raw.action.prod (t i).action.toPerm)).map Prod.fst) = _
    rw [List.map_map]
    rfl
  have p : PermList Γ (fun i => (x i).E.base.gens.map (x i).E.raw.action) := by
    apply Word.congr (g.compressed h.size)
    intro i
    change _ = (Codec.permutation (x i).s).list.put
      ((Fibers.compress (x i).E.raw (x i).E.gens).map (x i).E.raw.action)
    rw [Fibers.compress_map]
  have c := action_on (fun i => (x i).E.raw) (fun i => (t i).action)
    (fun i => (x i).E.base.gens) h.size n cols p
  exact ⟨packet_columns (fun i => (x i).E.base) (fun i => (t i).action)
    (fun i => (t i).cell) h.size n c (Restrict.matrix_word (t := q) w),h⟩

end GI.LogSquared.Wide.Wire.RelativeRun
end
