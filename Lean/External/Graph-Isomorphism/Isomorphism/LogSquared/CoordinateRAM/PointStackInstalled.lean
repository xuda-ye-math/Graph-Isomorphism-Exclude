module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackCost

@[expose] public section

/-! # Recover the input bases and comparison parameters of the installed solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard) [Fintype a.I]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {r n : ℕ} (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (b : Basis (Fin n) F V) (v z : V)

open GI.LogSquared.Models
open GI.LogSquared.Positions.Mixed
variable (c : CoverFacts) (f : PolarFacts)
    [Fact a.p.Prime] [Finite F] [DecidableEq F] [Algebra (ZMod a.p) F]
    {e : ℕ} (field : Basis (Fin e) (ZMod a.p) F)


def installedSetup : StackRead.Setup (a.installedWork M h main b v z c f field) where
  prime := inferInstance
  finite := inferInstanceAs (Finite F)
  decidable := inferInstanceAs (DecidableEq F)
  algebra := inferInstanceAs (Algebra (ZMod a.p) F)
  n := n
  e := e
  basis := b
  field := field
  main := main
  covers := c
  polar := f
  installed := by
    dsimp only [installedWork,installedStore,installedPlan,weightedPlan,scalarPlan,plan]
    rfl
  correction := by
    dsimp only [installedStore]
    rfl
  ticket l t i hi := installed_ticket a M h main b v z c f field t i hi

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
