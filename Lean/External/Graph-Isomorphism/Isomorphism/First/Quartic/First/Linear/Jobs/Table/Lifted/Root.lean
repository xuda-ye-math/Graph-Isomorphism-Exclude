module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Dispatch

@[expose] public section

/-!
# Rebuilding the compressed root columns

The outer transporter uses the complete original list of generators.
The nested stabilizer, however, uses the compressed list at the root.
We therefore recompute the columns of both actions on that list,
without changing the original transporter.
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

end GI.Quartic.TableRAM.Lifted
