module

public import Isomorphism.LogSquared.FrameRAM.CascadePath

@[expose] public section

/-! # Running the entire radical pass with short intermediate cosets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
open Blocks Blocks.Sections
variable {a : α → RadicalPass.Job} {k : α → ℕ} {f : α → Policy}

theorem runPass (hn : Num Γ (fun i => (a i).n)) (hk : Num Γ (fun i => (a i).limit))
    (hs : PermList Γ (fun i => (a i).seeds.entries.map (a i).act))
    (u : Grades Γ r b a k f) :
    ∃ (l : α → List Ticket) (v : ∀ i, RadicalPass.Route (a i) (k i)),
      Stage Γ (fun i => dialogue (f i) (l i))
        (fun i => Solvable.reply (a i).act (RadicalPass.Route.last v i).answer) ∧
      ∀ i, Bill (r i) (b i) (l i) (RadicalPass.Route.dims v i) := by
  obtain ⟨s,v,law,ok⟩ := choosePath hn u
  let visits := fun i => (List.finRange (a i).limit).flatMap (reachedCalls s v i)
  have one : Scan.Table Γ (fun i => (a i).act 1) :=
    Word.congr (Scan.Table.identity hn) fun i =>
      congrArg (Codec.permutation _).put (map_one (a i).act).symm
  have init : Word Γ (fun i => (a i).put 0 (a i).initial) :=
    (Word.bit _ true).append (Word.append hs one)
  have start : Word Γ (fun i => tape v i 0) :=
    init.congr fun i => (BoundedPass.read (S := fun i => (a i).State) (N := fun i => (a i).limit)
      (fun i => (a i).put) (fun i => (a i).initial) (RadicalPass.Route.next v) i 0 (Nat.zero_le _)).symm
  have len : ∀ i j, j ≤ (a i).limit →
      (tape v i j).length ≤ capacity (a i).n ((a i).n*(a i).n) := by
    intro i j hj
    rw [show tape v i j = _ from BoundedPass.read (S := fun i => (a i).State) (N := fun i => (a i).limit)
      (fun i => (a i).put) (fun i => (a i).initial) (RadicalPass.Route.next v) i j hj]
    exact BoundedPass.space (a i).act (a i).faithful _
  refine ⟨visits,v,weaken (fold (w := tape v) (f := f) (s := reachedCalls s v)
    start hk (turn s v law) (capacity_num hn (hn.mul hn)) len) (fun _ => rfl) ?_,?_⟩
  · exact fun i => BoundedPass.read (S := fun i => (a i).State) (N := fun i => (a i).limit)
      (fun i => (a i).put) (fun i => (a i).initial) (RadicalPass.Route.next v) i (a i).limit le_rfl
  intro i
  rw [RadicalPass.Route.dims,entries]
  exact Bill.collect _ (fun j => ok i ⟨j,RadicalPass.Route.reached v i j.val j.isLt.le⟩)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
