module

public import Isomorphism.LogSquared.FrameRAM.MarkTags
public import Isomorphism.LogSquared.FrameRAM.MarkAdmit

@[expose] public section

/-! # Enumerate all legal rows in a batch in the displayed letter order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.LogSquared.FrameRAM.Marks

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace Book
open scoped _root_.Classical
variable {v : Node} {s : List v.v.P.I} (D : v.Book s)
    (B : Finset v.v.P.I) (t m : ℕ)

abbrev frames := Pairs.scan D.vec.rows D.dual.rows (4*t+m)

def keep (x : v.axes.Frame) :=
  decide (v.axes.allowed t m x ∧ FrameTree.tags (A := v.axes) x ⊆ B)

def rows : List (Batch.Index v.axes B t m) :=
  ((D.frames t m).filter (keep (v := v) B t m)).pmap
    (P := fun x => v.axes.allowed t m x ∧ FrameTree.tags (A := v.axes) x ⊆ B)
    (fun x h => ⟨x,h⟩) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

theorem all (i : Batch.Index v.axes B t m) : i ∈ D.rows B t m := by
  apply List.mem_pmap_of_mem (a := i.val)
  exact List.mem_filter.mpr ⟨(Pairs.complete _ _ D.vec.all D.dual.all _ _).mpr
    (v.axes.allowed_length i.property.1),decide_eq_true i.property⟩

theorem bound :
    (D.rows B t m).length ≤ (D.vec.rows.length + D.dual.rows.length + 1)^(4*t+m) := by
  erw [rows,List.length_pmap]
  exact (List.length_filter_le _ _).trans (Pairs.count _ _ _)

abbrev mark (x : Batch.Index v.axes B t m) := D.stamp x.val

theorem table : (D.rows B t m).map (D.mark B t m) =
    ((D.frames t m).filter (keep (v := v) B t m)).map D.stamp := by
  erw [rows,List.map_pmap]
  exact List.pmap_eq_map _

end Book

end Node

end GI.LogSquared.FrameRAM
end
