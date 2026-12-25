module

public import Isomorphism.LogSquared.FrameRAM.LocalSiteLabels

@[expose] public section

/-! # Restricting each matrix chart to the actual label image -/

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
open DualAxis GI.Service
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}
variable {j : ∀ i, Fin (l i).length}

namespace Inventory
variable {v : Node} {r W u : ℕ} (b : Inventory v.profile r W u) (i : v.v.P.I)

abbrev localSpace := (b.front i).space.cut (v.labels i).range

end Inventory

namespace Loaded
variable (h : Loaded Γ l m t) (hj : Num Γ (fun i => (j i).val)) (d : Data Γ v)
include h hj d

theorem appears :
    Member Γ (a := fun i => ((t i).front ((l i).get (j i))).space)
      (fun i => ((v i).labels ((l i).get (j i))).range) := by
  apply Member.generated (h.current hj).toRead _
    (h.generatorsAt hj d)
  intro i
  erw [listGroup_map ((v i).labels ((l i).get (j i))) (v i).seeds,(v i).seed_top,Subgroup.map_top]

theorem projectedChart :
    Paired Γ (a := fun i => (t i).localSpace ((l i).get (j i)))
      (fun i => (t i).forms ((l i).get (j i))) :=
  (h.appears hj d).cut (h.current hj)

end Loaded
end Local

end Node

end GI.LogSquared.FrameRAM
end
