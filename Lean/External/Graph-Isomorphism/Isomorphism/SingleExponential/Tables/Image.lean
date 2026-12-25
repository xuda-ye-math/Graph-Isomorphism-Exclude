module

public import Isomorphism.SingleExponential.Tables.Dispatch

@[expose] public section

/-!
# Rebuilding the compressed root columns

The outer transporter uses the complete original list of generators.
The nested stabilizer, however, uses the compressed list at the root.
We therefore recompute the columns of both actions on that list,
without changing the original transporter.
-/

noncomputable section

namespace GI.Quartic.TableRAM.SingleExponential

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

section

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

open GI.Graph.FirstPlans.Frame.Layers (header packet columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open Primitive.Labelled

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : α → PrimitiveCase}

theorem columnHeader {s q : α → ℕ} (ys : ∀ i, Columns (s i) (q i))
    (hs : Num Γ s) (hq : Num Γ q) (h : Scan.Batch Γ ys) :
    Word Γ (fun i => First.Request.header (ys i)) :=
  hs.put.append (hq.put.append h)

theorem splitHeader {s q : α → ℕ} (ys : ∀ i, Columns (s i) (q i))
    (h : Word Γ (fun i => First.Request.header (ys i))) : Scan.Batch Γ ys := by
  apply Word.congr (h.afterFields (Num.const Γ 2))
  intro i
  rw [First.Request.header,Restrict.after_succ,Restrict.after_one]
  rfl

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev home : Place := ⟨c.x.session,c.x.pos,c.x.G,c.root⟩
abbrev board := c.z.t.board
abbrev parent := c.focus.σ
abbrev m := c.board.arity c.z.large
abbrev n := c.board.n
abbrev q := c.focus.q
abbrev pack := packet c.home.base c.board.action c.board.cell

theorem packet_eq : header c.home.base c.board.action ++ c.home.grid c.board.cell =
    c.pack.encode := by
  simp only [Subsets.Place.grid,pack,packet,Tables.Packet.encode,header,First.Request.header,
    List.append_assoc]
  rw [← List.append_assoc (Codec.nat.put (columns c.home.base c.board.action).length)]
  rfl

end PrimitiveCase

namespace Known

variable (k : Known Γ c)
include k

theorem weaken {e : β → α} (inc : Inclusion Γ Δ e) :
    Known Δ (fun i => c (e i)) := Given.weaken k inc

theorem size : Num Γ (fun i => (c i).x.s) := Given.size k
theorem child : Num Γ (fun i => (c i).n) := Session.Board.rows k.board
theorem parent : Num Γ (fun i => (c i).m) :=
  Session.Board.count (fun i => (c i).z.large) k.board
theorem arity : Num Γ (fun i => (c i).q) := Given.arity k

theorem child_columns :
    Scan.Batch Γ (fun i => columns (c i).home.base (c i).board.action) := by
  have batch := Session.Board.columns (b := fun i => (c i).board) k.board
  have u := columnHeader (fun i => columns (c i).x.R (c i).board.action)
    k.size k.child batch
  exact Adjusted.reduced_word (fun i => Adjusted.of_scope (c i).root (c i).board.action) u

theorem parent_columns :
    Scan.Batch Γ (fun i => columns (c i).home.base (c i).parent) := by
  have u := Session.Board.induced (fun i => (c i).z.large) k.board
  exact Adjusted.reduced_word (fun i => Adjusted.of_scope (c i).root (c i).parent) u

theorem compressed : Word Γ (fun i => (c i).pack.encode) := by
  have top := columnHeader _ k.size k.child k.child_columns
  have cells : Word Γ (fun i => (c i).home.grid (c i).board.cell) :=
    Restrict.matrix_word (t := fun i => (c i).board.table) k.board
  exact (top.append cells).congr (fun i => (c i).packet_eq)

end Known

end

/-!
## The exact generator list in the nested scope

The compressed outer list is used only to read stabilizer columns.
The compressed list for the fixed scope becomes the raw generator
list for its composition with the root. A final compression produces
precisely the columns of the nested presentation.
-/

section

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

end

/-!
## Reading the aligned grid in the nested presentation

The chosen transport comes from the uncompressed scan. After shifting
each representative, the parent action decides whether a lift is in
the stabilizer. This reproduces the total back map even on irrelevant
entries outside the stabilizer.
-/

section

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

end

/-!
## Preparing the primitive image at the original degree

The projection records the full covering action. The image generator
list is compressed once more before the radical computation. Both
lists are retained in their respective order.
-/

section

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev rawImage := c.block.raw c.scope
abbrev image := c.block.task c.scope
abbrev proj := c.block.projection c.scope
theorem aut : GI.Simple.ExceptionalAut.{0} c.x.d Row.Enumeration.familyExponent := c.x.main.aut

abbrev prepared := Row.Enumeration.prepare (a := Row.Enumeration.familyExponent)
  (Row.seed 0) c.x.hd c.aut c.image
abbrev radical := c.prepared.z
abbrev interval := c.prepared.path

theorem raw_action : c.rawImage.gens.map c.rawImage.action =
    c.base.gens.map c.aligned.action.toPerm := by
  change (c.base.gens.map c.aligned.action.toPerm.rangeRestrict).map
    c.aligned.action.toPerm.range.subtype = _
  rw [List.map_map]
  rfl

theorem image_action : c.image.gens.map c.image.P.subtype =
    compressGenerators (c.base.gens.map c.aligned.action.toPerm) := by
  rw [← c.raw_action]
  exact Fibers.compress_map c.rawImage c.rawImage.gens

end PrimitiveCase

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : α → PrimitiveCase}

namespace Known

variable (k : Known Γ c)
include k

theorem image_data : First.Affine.Data Γ (fun i => (c i).image) := by
  have threshold : Num Γ (fun i => SplitWork.threshold (c i).image) :=
    (Cap.fixed_power k.price 14).mul (Cap.fixed_power k.measure 14)
  have raw := k.action.compressed k.arity
  exact ⟨⟨k.arity,threshold,Word.congr raw (fun i => congrArg
    (Codec.permutation _).list.put (c i).image_action.symm)⟩,k.degree,k.measure,k.price⟩

theorem profile :
    Word Γ (fun i => First.Affine.profile
      (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).z.toState) := by
  by_cases hn : Nonempty α
  · obtain ⟨i⟩ := hn
    let aut : Primitive.Abelian.Family Row.Enumeration.familyExponent :=
      fun _ _ => (c i).x.main.aut
    exact Lifted.Preparation.profile (a := Row.Enumeration.familyExponent) (d := fun i => (c i).x.d)
      (Row.seed 0) (fun i => (c i).x.hd) (fun i => (c i).aut)
      (fun i => (c i).image) aut k.image_data
  exact (Word.const Γ []).congr (fun i => (hn ⟨i⟩).elim)

theorem radical :
    Image.Given Γ (fun i => (c i).image) (fun i => (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).z.base) :=
  (First.Affine.Refine.split_node (U := fun i => (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).z.base) k.arity k.profile).1

theorem interval : Word Γ (fun i => First.Quartic.series
    (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).path) :=
  Lifted.Preparation.interval (a := Row.Enumeration.familyExponent) (d := fun i => (c i).x.d)
      (Row.seed 0) (fun i => (c i).x.hd) (fun i => (c i).aut)
    (fun i => (c i).image) k.image_data.toData k.profile

end Known

end

end GI.Quartic.TableRAM.SingleExponential
