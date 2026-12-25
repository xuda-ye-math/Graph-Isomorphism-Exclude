module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossFront

@[expose] public section

/-! # Reading the two representations at each selected diagonal -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
open ListedPair.Strata ListedPair.Strata.Layout
variable {z : α → Cross} {d : ∀ i, (z i).Split}
namespace Listed
variable (h : Listed Γ d)
include h

theorem frontRead : Front.Read Γ (fun i => (z i).front) := by
  refine ⟨h.count,?_,⟨h.count,?_⟩,⟨h.count,?_⟩,?_,?_⟩
  · intro β Δ e k j hj
    dsimp only [front,Front.inherited,Decomposition.piece,Decomposition.tag] at *
    exact (Listed.chosen (z := fun i => z (e i)) (h.pull k) (j := j) hj).inherited
  · intro β Δ e k j hj
    exact (Listed.chosen (z := fun i => z (e i)) (h.pull k) (j := j) hj).length
  · intro β Δ e k j hj
    exact (Listed.chosen (z := fun i => z (e i)) (h.pull k) (j := j) hj).formLength
  · intro β Δ e k j hj x hx y hy
    dsimp only [front, Front.A, Front.localAction, Numbered.testVector, pairedActions,
      Decomposition.piece, Decomposition.tag] at x hx y hy ⊢
    exact (Listed.chosen (z := fun i => z (e i)) (h.pull k) (j := j) hj).vector y x hy hx
  intro β Δ e k j hj x hx y hy
  dsimp only [front, Front.A, Front.localAction, Numbered.testForm, pairedActions,
    Decomposition.piece, Decomposition.tag] at x hx y hy ⊢
  exact (Listed.chosen (z := fun i => z (e i)) (h.pull k) (j := j) hj).form y x hy hx

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end

