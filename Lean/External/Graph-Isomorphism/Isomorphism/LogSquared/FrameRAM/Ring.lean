module

public import Isomorphism.LogSquared.FrameRAM.Coefficients

@[expose] public section

/-! # Recover multiplication from a faithful right action -/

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

open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] coeffAlg coeffTower oppTower

open GI.RAM.Auxiliary.SingleExponential.BasisRAM

theorem Data.representation (h : Data Γ a) :
    BasisRAM.Map Γ (fun i => (a i).scalarBasis) (fun i => rowEndBasis (a i).native)
      (fun i => (a i).coeffMap.toLinearMap) := by
  refine ⟨h.source,h.target.endBasis,?_⟩
  let m := fun i => (a i).B.m * (a i).B.e
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply h.source.collect (fun i => rowEndBasis (a i).native)
    (fun i => (a i).coeffMap.toLinearMap)
  exact (h.pull inc).operatorWord (fun z => (a z.1).scalarBasis z.2)
    ((h.source.liftFin m).entry Sigma.snd (Num.finIndex Γ m))

theorem Data.algebra (h : Data Γ a) (hf : ∀ i, Function.Injective (a i).coeffMap) :
    Nonunit.Visible Γ (fun i => (a i).scalarBasis) :=
  restricted h.target.endRing (fun i => (a i).coeffMap) hf h.representation

theorem Data.certified (h : Data Γ a) (hf : ∀ i, Function.Injective (a i).coeffMap)
    (s : Solved Γ a) : Certified Γ a :=
  h.certificate (h.algebra hf) s

end Node

end GI.LogSquared.FrameRAM
end
