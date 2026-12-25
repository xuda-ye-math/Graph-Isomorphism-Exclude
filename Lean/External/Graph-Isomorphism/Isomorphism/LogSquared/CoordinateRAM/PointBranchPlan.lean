module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightSolve

@[expose] public section

/-! # Separate the table calls from the single correction on a successful answer -/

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
open Module GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.RAM.ShortRead
open GI.LogSquared.Positions.Mixed (limit level)
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

structure BranchPlan (a : PointBoard) (r : ℕ) where
  layout : LinearLayout a.A a.w a.u r a.p
  table : a.upper → a.Batches r
  correction : a.upper → GeneratorCoset a.fixedGroup → Option (GeneratorCoset a.fixedGroup)

namespace BranchPlan
variable {a : PointBoard} {r : ℕ} [Fintype a.I] (d : a.BranchPlan r)

abbrev trial := a.onNames d.layout d.table
def answers : a.BranchAnswers :=
  fun t => (d.trial t).bind (d.correction t)

abbrev result := a.round d.answers

end BranchPlan

variable (a : PointBoard) [Fintype a.I]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {r n : ℕ} (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (b : Basis (Fin n) F V) (v z : V)
    (c : a.upper → Tables.Subset.Cells a.fixedGroup (Short a.A a.w a.u r))
    (service : LinearReplies a.D (namedMap a.D a.upper.subtype) (named a.D a.upper.subtype)
      (F := F) (V := V) (a.upper.subtype_injective.comp a.fixedGroup.subtype_injective) h main)

def plan : a.BranchPlan r where
  layout := h
  table := c
  correction t u :=
    (recover a.D (namedMap a.D a.upper.subtype) (named a.D a.upper.subtype)
      (a.D.context M) v z t.val u
      (a.upper.subtype_injective.comp a.fixedGroup.subtype_injective)
      h main b (Basis.singleton (Fin 1) F)).run (service u)

theorem plan_matches :
    (a.plan M h main b v z c service).answers =
      a.corrected M h main b v z c (namesIntersection a.D h a.s) service := by
  funext t
  unfold BranchPlan.answers BranchPlan.trial corrected oneBranch
  dsimp only [plan,onNames]
  generalize a.relaxed h c (namesIntersection a.D h a.s) t = y
  cases y <;> simp only [GI.LogSquared.Positions.Mixed.Chart.optional,Option.bind,
    Subgroup.coe_subtype]

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
