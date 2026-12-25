module

public import Isomorphism.LogSquared.FrameRAM.OrderedOperator
public import Isomorphism.LogSquared.FrameRAM.OrderedClosure
public import GIReduce.Vector.SingleExponential.Algebra

@[expose] public section

/-! # Build a spanning list from induced coefficients and signed local generators -/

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

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open GI.Position.Batches.Context.Corrections
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {ys : ∀ i, List (b i).node.Y}

theorem writeRows (s : ∀ i, List (RowEnd ((b i).node.F) (b i).U))
    (w : Archive.Visible Γ (fun i => (b i).endRow) s) :
    Word Γ (fun i => Elimination.rows (b i).cols.tests (s i)) := by
  have t := Elimination.map_rows (p := fun i => (b i).node.p)
    (V := fun i => RowEnd ((b i).node.F) (b i).U)
    (cs := fun i => (b i).cols.tests) (l := s) (fun _ => id)
    w.count w.entries
  exact t.congr fun i => congrArg (Elimination.rows (b i).cols.tests) (List.map_id _)


variable (s : ∀ i, List (b i).group) (h : Board Γ b l ys)
    (hs : PermList Γ (fun i => (s i).map (b i).repr))
include h hs

theorem Board.signed : PermList Γ (fun i => (signs (s i)).map (b i).repr) := by
  apply Word.congr (hs.letters h.data.degree)
  intro i
  simp only [signs,Sift.letters,List.map_append,List.map_map,Function.comp_def,map_inv]

set_option maxHeartbeats 500000 in
theorem Board.seedRows : Word Γ (fun i => Elimination.rows (b i).cols.tests
    ((b i).lifts.seeds (s i) (b i).induced)) := by
  let u := fun i => signs (s i)
  let n := fun i => (u i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have v := h.signed s hs
  have t := Atom.Probe.entries (l := u) (f := fun i => (b i).repr) v h.data.degree
  have k := Atom.Probe.count (l := u) (f := fun i => (b i).repr) v
  have a := (h.pull inc).motion (fun z => (u z.1).get z.2) t
  have y := Elimination.map_rows (p := fun i => (b i).node.p)
    (V := fun i => RowEnd (b i).node.F (b i).U)
    (cs := fun i => (b i).cols.tests) (l := u) (fun i g => ((b i).lifts.lift g).val) k a
  exact Elimination.append_rows (writeRows _ h.toRead.induced) y

theorem Board.terms : Word Γ (fun i => Elimination.rows (b i).cols.tests
    ((b i).lifts.saturated (s i) (b i).induced (Coordinates.fromBasis (b i).slotBasis))) :=
  h.toRead.saturate (fun i => (b i).lifts.seeds (s i) (b i).induced) (h.seedRows s hs)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
