module

public import Isomorphism.LogSquared.FrameRAM.MatrixBudget

@[expose] public section

/-! # The radical of the vector image lifts to the full solvable radical -/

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
open GI.LogSquared.Positions GI.RAM.ShortRead
namespace MatrixImage
open GI.Vector.Homogeneous.Terminal

variable (v : Node)
def test (g : v.H) : Bool := decide (quotient v g = 1)
theorem test_iff (g : v.H) : test v g ↔ quotient v g = 1 := decide_eq_true_iff

def computed : Radical.Done (quotient v) (Fintype.card (Fin v.degree)) :=
  let _ : DecidableEq v.H := (view v).eqG
  Radical.compute (view v).D (quotient v) (projection v).rangeRestrict_surjective
    (gamma v) v.seeds v.seed_top (test v) (test_iff v)

abbrev subgroup := (computed v).node.group
abbrev generators := (computed v).node.gens

theorem short : (generators v).length ≤ v.degree^2 := by
  simpa only [Fintype.card_fin] using (computed v).node.short

theorem radical (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput) :
    Group.IsSolvable (subgroup v) := by
  have _ := solvable v hs gap
  have _ := (computed v).soluble
  apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion (computed v).hidden)
    ((quotient v).subgroupMap (subgroup v))
  intro x hx
  exact ⟨⟨x.val,congrArg Subtype.val (MonoidHom.mem_ker.mp hx)⟩,rfl⟩

theorem largest (M : Subgroup v.H) [M.Normal] [Group.IsSolvable M] :
    M ≤ subgroup v :=
  (computed v).contains M inferInstance
    (Group.isSolvable_of_surjective ((quotient v).subgroupMap_surjective M))

theorem free (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput) :
    RadicalFree (v.H ⧸ subgroup v) := by
  let _ := Finite.of_injective _ v.faithful
  let _ := radical v hs gap
  exact RadicalFree.quotient _ (fun M _ _ => largest v M)

end MatrixImage

end Node

end GI.LogSquared.FrameRAM
end
