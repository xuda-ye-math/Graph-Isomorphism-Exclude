module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameRound

@[expose] public section

/-! # Identify the branch reader with the answer used by the scalar chart -/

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
    (E : Choices a.D (a.D.context M) v)
    (c : a.upper → Tables.Subset.Cells a.fixedGroup (Short a.A a.w a.u r))
    (f : ∀ q : Coupling.Pair a.fixedGroup, q.Reply)
    (service : LinearReplies a.D (namedMap a.D a.upper.subtype) (named a.D a.upper.subtype)
      (F := F) (V := V) (a.upper.subtype_injective.comp a.fixedGroup.subtype_injective) h main)

def relaxed : a.BranchAnswers :=
  solve a.D a.upper.subtype a.upper.subtype_injective h a.sources a.sources_top c f

def corrected : a.BranchAnswers :=
  oneBranch a.D a.upper.subtype (a.D.context M) v z a.upper.subtype_injective h main
    b (Basis.singleton (Fin 1) F) (a.relaxed h c f) service

theorem deliver_round [Finite F] (hc : Ready a.D M h a.s v z E c) :
    (deliver a.D M h main a.s b v z E c f service hc).answer =
      a.round (a.corrected M h main b v z c f service) := rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
