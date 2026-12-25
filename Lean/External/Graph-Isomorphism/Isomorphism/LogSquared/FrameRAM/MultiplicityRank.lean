module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityRealize

@[expose] public section

/-! # The cyclic rank bound for any band chart in the computed factor order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

open Blocks Blocks.Motion Blocks.Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal] [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)
    {P : Motion.Presentation p M.action.twist N} (R : ArrayChart (bandAction M) P)

variable (i : Fin P.n)
local notation "T" => topChart M P

def intoTopBlock : R.Block i →ₗ[P.D.K i] (T).Block i where
  toFun x := (T).coord (toTop M (R.put i x)) i
  map_add' x y := by erw [R.put_add,map_add,map_add,Pi.add_apply]
  map_smul' b x := by
    obtain ⟨a,ha⟩ := P.coefficient_onto i (Matrix.scalar _ b)
    erw [R.put_smul i a b ha,map_smul,(T).right,ha,ArrayChart.times_scalar]
    rfl

theorem intoTopBlock_put (x : R.Block i) :
    (T).put i (intoTopBlock M R i x) = toTop M (R.put i x) := by
  obtain ⟨a,ha⟩ := project_surjective P.chart (Pi.single i 1)
  change (T).put i ((T).coord _ i) = _
  erw [← (T).mask i a ha,← map_smul,R.mask i a ha,R.at_put]

theorem intoTopBlock_inj : Function.Injective (intoTopBlock M R i) := by
  intro x y he
  have eq := congrArg ((T).put i) he
  rw [intoTopBlock_put,intoTopBlock_put] at eq
  exact (R.at_put i x).symm.trans ((congrArg (fun z => R.coord z i)
    (toTop_inj M eq)).trans (R.at_put i y))

theorem embedsAt {X : Submodule A M.W} {x : M.W} (hx : X = Submodule.span A {x}) :
    Embeds (R.chunk i (piece M X)) := by
  refine ⟨(T).copies i,(T).coord ((radical A M.W).mkQ x) i,
    (intoTopBlock M R i).domRestrict _,(intoTopBlock_inj M R i).comp Subtype.val_injective,?_⟩
  intro y
  obtain ⟨a,ha⟩ := piece_cyclic M hx _ ((R.put_mem i _ y.val).mpr y.property)
  exact ⟨P.coefficient i a,((T).right a _ i).symm.trans
    (congrArg (fun z => (T).coord z i) ha)⟩

end Multiplicity

end GI.LogSquared.FrameRAM
end
