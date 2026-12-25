module

public import Isomorphism.LogSquared.FrameRAM.Barrier
public import GIReduce.LogSquared.Positions.TreePassiveBatches

@[expose] public section

/-! # Convert a single row comparison into a constraint on differences -/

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

open Batch
variable (v : Node) (B : Finset v.v.P.I) (K : Subgroup v.H) [K.Normal]
    (E : v.v.q.task.Corrections ⊤ (v.v.q.task.orbitSpan K v.left))
    (d : Batch.Step v.v.q.task K v.left v.right)

abbrev rowTarget :=
  d.candidate E (v.inside B)
    (Focus.marksAt v.axes (sourceGroup v.v.q.task K v.left).subtype B v.z.t GI.LogSquared.Positions.Test.familyCap)

theorem rowNecessary : v.solutions ⊆ v.rowTarget B K E d :=
  fun _ hg => Step.necessary _ _ _ d hg

theorem rowRestricts (main : CFSG) (hc : v.v.q.task.Commutes K (v.inside B)) :
    v.Restricts B (v.rowTarget B K E d) := by
  intro P he hb x hx hg
  have _ := he.1
  have _ := Finite.of_injective _ v.faithful
  have _ : ∀ i, Finite (v.axes.E i) := v.v.P.fields
  exact Passive.locked v.axes v.passiveMap v.labels v.v.q.task v.left B K E v.z.t P v.detects
    hc hb (fun g h => Step.difference _ _ _ d hx (hg g h)) main he.2

end Node

end GI.LogSquared.FrameRAM
end
