module

public import Isomorphism.LogSquared.FrameRAM.ColumnSpaces

@[expose] public section

/-! # Compute the generating lists of both compressed spaces and their ambient module -/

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
namespace Column
variable (v : Node) (i : Fin v.B.m)

open Plane GI.RAM.Quartic.Elimination
open GI.LogSquared.Wide.Wire.CoordinatePlay
attribute [local instance] Node.restrict Node.tower
variable {a : α → Node} (h : Data Γ a) (j : ∀ i, Fin (a i).B.m) (hj : Num Γ (fun i => (j i).val))
include h hj

theorem projectList (l : ∀ i, List (a i).V) (hl : Word Γ (fun i => rows (a i).tape.tests (l i))) :
    Word Γ (fun i => rows (a i).tape.tests ((l i).map (project (a i) (j i)))) := by
  let n := fun i => (l i).length
  have w := all_rows (p := fun i => (a i).p) (V := fun i => (a i).V)
    (xs := l) (cs := fun i => (a i).tape.tests) h.scalar.width hl
  have t := h.applyCoeff (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
    (fun z => j z.1) (fun z => (l z.1).get z.2) (hj.liftFin n) w
  exact map_rows (p := fun i => (a i).p) (V := fun i => (a i).V) (l := l)
    (cs := fun i => (a i).tape.tests) (fun i => project (a i) (j i)) (count hl) t

theorem hostRead :
    Display Γ (d := fun i => source (a i)) (fun i => host (a i) (j i)) := by
  have b := TowerReduction.direct (fun i => (a i).B.space) h.field h.n
  exact (fromData h).generate _ _ (fun i => generates (a i) (j i))
    (projectList h j hj (fun i => lines (a i)) b.vectors)

theorem labelRead (x : ∀ i, (a i).V) (hx : Word Γ (fun i => (a i).put (x i))) :
    Display Γ (d := fun i => source (a i)) (fun i => label (a i) (j i) (x i)) :=
  (fromData h).generate _ _ (fun i => columnSpan (a i) (j i) (x i))
    (projectList h j hj (fun i => (a i).orbit (x i)) (h.cyclic x hx))

theorem endpointRead (x : ∀ i, (a i).V) (hx : Word Γ (fun i => (a i).put (x i))) :
    Display Γ (d := fun i => chart (a i) (j i)) (fun i => endpoint (a i) (j i) (x i)) :=
  (hostRead h j hj).restrict (labelRead h j hj x hx)
end Column

end Node

end GI.LogSquared.FrameRAM
end
