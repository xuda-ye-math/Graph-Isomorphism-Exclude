module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Legend
public import Isomorphism.LogSquared.RelativeRAM.Table.End

@[expose] public section

/-! # Recomputing least block labels and the parent action -/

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

open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header packet rows_eq parent_header)
variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas} {z : ∀ i, (x i).Task}
    {b : ∀ i, (x i).Board (z i)}

namespace Atlas.Board

variable (word : Word Γ (fun i => (b i).word))
include word

theorem rows : Num Γ (fun i => (b i).n) :=
  Restrict.rows_num (t := fun i => (b i).table) word

theorem cell_word (u v : ∀ i, Fin (b i).n)
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Word Γ (fun i => (x i).self.reply ((b i).cell (u i) (v i))) :=
  Restrict.select_word (t := fun i => (b i).table) word (u := u) (v := v) hu hv

variable (h : ∀ i, 2 ≤ (b i).n)
include h

theorem labels : Word Γ (fun i => legend ((b i).parent (h i))) := by
  have hs := Parent.rows_word (t := fun i => (b i).table) word
  exact GI.Quartic.TableRAM.labelWord (fun i => (b i).action) (fun i => (x i).E.base.gens)
    (fun i => (x i).E.base.generated) h
    (hs.congr fun i => rows_eq (x i).E.base (b i).action (b i).cell)

theorem count : Num Γ (fun i => (b i).arity (h i)) :=
  (labels word h).headField.congr (fun _ => field_zero _ _)

theorem induced : Word Γ (fun i => header (x i).E.base ((b i).upper (h i))) := by
  let p := fun i => parentData (x i).E.base ((b i).parent (h i)) (b i).cell
  have wire : Word Γ (fun i => (p i).wire) := (labels word h).append word
  exact (Parent.Data.upper_word wire).congr
    (fun i => parent_header (x i).E.base ((b i).parent (h i)) (b i).cell)

end Atlas.Board

end GI.LogSquared.Wide.Wire.RelativeRun
end
