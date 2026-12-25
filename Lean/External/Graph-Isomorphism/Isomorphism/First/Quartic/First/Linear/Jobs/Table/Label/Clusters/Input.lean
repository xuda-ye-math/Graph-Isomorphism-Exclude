module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Matrix
public import GIMachine.First.Quartic.TerminalPad.Cell

@[expose] public section

/-!
# Point leaves and their local budgets

A leaf retains the original two actions. Its two row selections
produce the padded matrix in point coordinates. The only cap used
for a long fibre bounds the smaller of the action order and the
number of subsets. The mode is used to prove this inequality.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

structure Input where
  p : Problem
  f : Leaf p

namespace Input

variable (z : Input)

abbrev D : Place := ⟨z.p.x,z.p.hd,z.p.H,z.p.S⟩
abbrev point := z.f.point
abbrev padded : Cells z.p.H z.p.n := z.point.pad z.p.S z.f.L z.f.B z.f.c
abbrev call := z.point.pair z.p.S z.p.x.r z.p.x.t z.p.hd z.padded
abbrev cells := z.point.clusterTable z.p.S z.p.x.r z.p.x.t z.p.hd z.padded
abbrev task := z.f.task

def board : Subsets.Board where
  D := z.D
  m := z.p.m
  c := z.cells.run z.p.x.f
  U := z.p.B
  room := allowance_clusters.trans z.p.area

abbrev count (a : Fin z.p.m) := (z.p.P.children a).points.length
abbrev order (a : Fin z.p.m) := z.point.localOrder z.p.S a

theorem budget (a : Fin z.p.m) (long : z.p.x.d < z.count a) :
    min (z.order a) (2 ^ z.count a) ≤ z.p.B := by
  have cap : 2 ^ z.p.u ≤ z.p.B := allowance_local.trans z.p.area
  have horder : z.order a = Nat.card (z.p.P.children a).action.toPerm.range :=
    z.point.order_exact z.p.S a
  rw [horder]
  cases z.p.z.mode with
  | standard mode =>
    cases mode with
    | listed h => exact min_le_of_left_le ((h a).trans cap)
    | natural h => exact min_le_of_right_le ((Nat.pow_le_pow_right (by decide) (h a)).trans cap)
  | letters short _ => exact False.elim (long.not_ge (short a))
  | mixed h =>
    exact min_le_of_left_le (((h a).resolve_right fun ht => long.not_ge ht.1).trans cap)

theorem task_log :
    z.D.log z.task = z.D.log z.cells ++ z.D.log z.board.task := by
  rw [Subsets.Place.log,task,Leaf.task,Point.solve,Query.requests,Query.requests_bind]
  rfl

theorem task_out : z.D.out z.task = z.D.out z.board.task := by
  rw [Subsets.Place.out,task,Leaf.task,Point.solve,Query.run,Query.run_bind]
  rfl

end Input

structure Given {α : Type} (Γ : Context α) (z : α → Input) : Prop
    extends Access Γ (fun i => (z i).p) where
  board : Word Γ (fun i => (z i).D.grid (z i).padded)

variable {α β : Type} {Γ : Context α} {z : α → Input}

theorem Given.weaken {Δ : Context β} {e : β → α} (k : Given Γ z) (inc : Inclusion Γ Δ e) :
    Given Δ (z ∘ e) :=
  ⟨k.toAccess.weaken inc,k.board.pull e inc.port inc.value⟩

theorem Given.scope (k : Given Γ z) : Subsets.Data Γ (fun i => (z i).D) :=
  ⟨k.size,k.toKnown.gens,k.ambient⟩

theorem read (k : Access Γ (fun i => (z i).p)) (hj : Num Γ (fun i => (z i).f.j.val))
    (hr : Word Γ (fun i => Restriction.rect (z i).p.base (z i).f.L (z i).f.B (z i).f.c)) :
    Given Γ z := by
  refine ⟨k,grid_word (p := fun i => (z i).D) k.n (fun i => (z i).padded) ?_⟩
  intro β Δ e inc a b ha hb
  have h := k.weaken inc
  exact TerminalPad.padded_cell (fun i => (z (e i)).p.S) (fun i => (z (e i)).point)
    (fun i => (z (e i)).f.L) (fun i => (z (e i)).f.B) (fun i => (z (e i)).f.c)
    a b ⟨h.size,h.n,h.points⟩ (hj.pull e inc.port inc.value) (hr.pull e inc.port inc.value) ha hb

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

