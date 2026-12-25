module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Nested

@[expose] public section

/-!
# Reading the aligned grid in the nested presentation

The chosen transport comes from the uncompressed scan. After shifting
each representative, the parent action decides whether a lift is in
the stabilizer. This reproduces the total back map even on irrelevant
entries outside the stabilizer.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

open GI.Graph.FirstPlans.Frame.Layers (header packet columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open Primitive.Labelled

open GI.RAM.First.Quartic

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev shifted (i j : Fin c.q) := c.aligned.adjusted i j

theorem shift_eq (i j : Fin c.q) :
    (c.shifted i j).map (GeneratorCoset.project c.home.base.action) =
      Adjusted.adjusted c.focus.raw i j := by
  unfold shifted Aligned.adjusted
  erw [Fixed.shift_project,map_inv]
  rfl

end PrimitiveCase

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : α → PrimitiveCase}

namespace Known

variable (k : Known Γ c)
include k

theorem shifted : Word Γ (fun i => (c i).home.grid (c i).shifted) := by
  apply (Adjusted.adjusted_word (v := fun i => (c i).focus.raw) (Given.raw k)).congr
  intro i
  exact congrArg (Tables.Packet.matrixCodec (c i).x.s (c i).q).put
    (funext fun a => funext fun b => ((c i).shift_eq a b).symm)

theorem restriction : Word Γ (fun i => (c i).place.grid (c i).cell) := by
  apply Clusters.grid_word (p := fun i => (c i).place) k.arity (fun i => (c i).cell)
  intro β Δ e inc a b ha hb
  have sub := Known.weaken k inc
  have cell := Restrict.cell_word sub.size sub.arity sub.shifted ha hb
  have selected : Word Δ (fun i => (c (e i)).home.wire
      ((c (e i)).shifted (a i) (b i))) :=
    cell.congr (fun i => (c (e i)).home.grid_get _ (a i) (b i))
  have motion : LabelScheme.Actions Δ (fun i => (c (e i)).home.base)
      (fun i => (c (e i)).parent) :=
    ⟨sub.size,sub.parent,sub.parent_columns⟩
  exact Clusters.Clip.reply motion (fun i => (c (e i)).z.a) sub.left
    (fun i => (c (e i)).shifted (a i) (b i)) selected

end Known

end GI.Quartic.TableRAM.Lifted
