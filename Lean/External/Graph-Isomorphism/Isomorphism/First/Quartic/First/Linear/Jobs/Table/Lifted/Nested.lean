module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Root

@[expose] public section

/-!
# The exact generator list in the nested scope

The compressed outer list is used only to read stabilizer columns.
The compressed list for the fixed scope becomes the raw generator
list for its composition with the root. A final compression produces
precisely the columns of the nested presentation.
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

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev probe := bundle c.home.base c.focus.p c.z.a c.z.b c.focus.c
abbrev search := transporter c.home.base c.parent c.z.a c.z.b

theorem present : c.search.isSome := by
  obtain ⟨g,hg⟩ := c.board.orbit c.z.large c.z.a c.z.b
  have he : g ∈ (GeneratorCoset.interpret c.search).solutions := by
    rw [search,transporter_exact]
    exact hg
  cases e : c.search with
  | none =>
    rw [e] at he
    exact False.elim he
  | some _ => rfl

abbrev transport := c.search.get c.present
abbrev raw := First.Blocks.raw c.home.base c.focus.p c.z.a c.focus.c c.transport.rep

theorem found : transporter c.home.base c.parent c.z.a c.z.b = some c.transport :=
  (Option.some_get c.present).symm

theorem probe_output : c.probe.output = true :: c.raw.encode := by
  rw [probe,output_wire,alignOutput,c.found]
  rfl

abbrev cols := columns c.base c.aligned.action

end PrimitiveCase

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : α → PrimitiveCase}

namespace Known

variable (k : Known Γ c)
include k

theorem probe : Word Γ (fun i => (c i).probe.wire) := by
  have cl := Session.Board.labels (fun i => (c i).z.large) k.board
  have up := columnHeader _ k.size k.parent k.parent_columns
  have word := k.left.put.append (k.right.put.append (up.append (cl.append k.compressed)))
  exact word.congr (fun i =>
    (wire_eq (c i).home.base (c i).focus.p (c i).z.a (c i).z.b (c i).focus.c).symm)

theorem stabilizer_header : Word Γ (fun i => First.Request.header (c i).raw.stabilizers) := by
  have out := First.Align.Bundle.output_word (z := fun i => (c i).probe) k.probe
  have word : Word Γ (fun i => (c i).raw.encode ++ []) := by
    apply (out.drop (Num.const Γ 1)).congr
    intro i
    rw [(c i).probe_output,List.append_nil]
    rfl
  exact Adjusted.header_word word

theorem columns : Scan.Batch Γ (fun i => (c i).cols) := by
  have first := Adjusted.reduced_word
    (fun i => Adjusted.of_scope (c i).fixed (c i).aligned.action) k.stabilizer_header
  have middle := columnHeader _ k.size k.arity first
  exact Adjusted.reduced_word (fun i => Adjusted.of_scope (c i).scope (c i).aligned.action) middle

theorem home : Subsets.Data Γ (fun i => (c i).place) := by
  refine ⟨k.size,?_,(read (x := fun i => (c i).x.session) k.input).1.start⟩
  apply Word.congr (First.Direct.Extension.left k.size k.arity k.columns)
  intro i
  dsimp only [PrimitiveCase.cols,Graph.FirstPlans.Frame.Layers.columns]
  erw [List.map_map]
  rfl

theorem action :
    PermList Γ (fun i => (c i).base.gens.map (c i).aligned.action.toPerm) := by
  apply Word.congr (First.Direct.Extension.right k.size k.arity k.columns)
  intro i
  dsimp only [PrimitiveCase.cols,Graph.FirstPlans.Frame.Layers.columns]
  erw [List.map_map]
  rfl

end Known

end GI.Quartic.TableRAM.Lifted
