module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Cell
public import GIMachine.Quartic.Affine.Nonunit.Visible

@[expose] public section

/-!
# Generator matrices and permutation data for a label space
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

/-- A vector is given over the original field. A coefficient is displayed
using the prime basis supplied by the chief series. -/
def CoordinatesAt (Γ : Formula.Context α) (x : α → Cell) (w : ∀ i, (x i).V) :=
  Word (Γ.bindFin fun i => (x i).n) (fun z => (x z.1).coordinate (w z.1) z.2)

/-- Each column is the image of a basis vector. The outer index is the
input column and the inner index is the output coordinate. -/
def Matrices (Γ : Formula.Context α) (x : α → Cell)
    (T : ∀ i, (x i).V ≃ₗ[(x i).F] (x i).V) :=
  CoordinatesAt (Γ.bindFin fun i => (x i).n) (x ∘ Sigma.fst)
    (fun z => T z.1 ((x z.1).D.basis z.2))

/-- A common nonzero scaling of an entire matrix is harmless. -/
def Lifts (Γ : Formula.Context α) (x : α → Cell) :=
  ∃ T : ∀ i, Fin (x i).D.ambient.length → ((x i).V ≃ₗ[(x i).F] (x i).V),
    (∀ i j, ∃ c : (x i).Fˣ, ∀ y, T i j y =
      (c : (x i).F) • (x i).D.model.act ((x i).D.ambient.get j) y) ∧
    Matrices (Γ.bindFin fun i => (x i).D.ambient.length) (x ∘ Sigma.fst)
      (fun z => T z.1 z.2)

structure Feed (Γ : Formula.Context α) (x : α → Cell) : Prop where
  fieldData : Nonunit.Visible Γ (fun i => (x i).e)
  dimension : Num Γ (fun i => (x i).n)
  source : CoordinatesAt Γ x (fun i => (x i).source)
  target : CoordinatesAt Γ x (fun i => (x i).target)
  lifts : Lifts Γ x

/-- In both permutation tables the position prefix is in the order of
`D.positions`. The suffix is in the order of `D.presentation.domain.points`,
so it follows the local rosters within the consecutive position blocks. -/
structure Roster (Γ : Formula.Context α) (x : α → Cell) : Prop where
  positions : Num Γ (fun i => (x i).size)
  points : Num Γ (fun i => (x i).points)
  ambient : PermList Γ (fun i => (x i).R.ambient.map (x i).amb)
  actual : PermList Γ (fun i => (x i).R.actual.map (x i).act)
  anchors : Word Γ (fun i => (x i).anchors)
  letters : Num (Γ.bindFin fun i => (x i).size)
    (fun z => bit ((x z.1).Y.letter ((x z.1).Y.color ((x z.1).slot z.2))))
  colors : Num ((Γ.bindFin fun i => (x i).size).bindFin fun z => (x z.1).size)
    (fun z => bit ((x z.1.1).Y.color ((x z.1.1).slot z.1.2) =
      (x z.1.1).Y.color ((x z.1.1).slot z.2)))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

