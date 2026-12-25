module

public import Isomorphism.LogSquared.FrameRAM.CoveredBranch
public import Isomorphism.LogSquared.FrameRAM.CascadeDualResponse
public import Isomorphism.LogSquared.FrameRAM.CascadeDualMany

@[expose] public section

/-! # Projection and reunion of complete replies to a right coset cover -/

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
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.Position.Batches.Mixed GI.FiniteAlgebra.Dispatch GI.RAM.Auxiliary.SingleExponential.Double
namespace Response

section
variable {G : Type} [Group G] (K : Subgroup G) (A : Set G)
    (l : List G) (r : G → Option (GeneratorCoset K))

abbrev shifted (g : G) := {x : K | x.val * g ∈ A}
abbrev piece (t : G) := Result.shift K.subtype t (r t)
abbrev merge := GeneratorCoset.merge (l.map (piece K r))

theorem union (cover : Covers K l) (closed : TernaryClosed A)
    (ok : ∀ t, answers (r t) = shifted K A t) : answers (merge K l r) = A := by
  have he (t : G) : answers (piece K r t) = A ∩ RightSet K t := by
    erw [piece,Result.shift_exact,ok,shifted,Result.shifted_hits]
  refine Prefix.union_map l (piece K r) A closed ?_
  intro g
  constructor
  · rintro ⟨u,_,hu⟩
    rw [he] at hu
    exact hu.1
  intro hg
  obtain ⟨t,ht,hg'⟩ := cover g
  exact ⟨t,ht,by rw [he]; exact ⟨hg,hg'⟩⟩

end
end Response
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
