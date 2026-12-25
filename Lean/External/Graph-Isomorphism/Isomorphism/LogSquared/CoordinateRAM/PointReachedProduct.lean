module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedSource
public import Isomorphism.LogSquared.CoordinateRAM.RowTape

@[expose] public section

/-! # The transported representative is the span representative followed by the branch offset -/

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

variable (src : Source a.D M h a.s v z) (t : a.upper) (k j : a.ShortRow r)

variable (q : GeneratorCoset a.fixedGroup)
open Coupling

variable (ht : t ∈ a.representatives) (hq : q ∈ (a.cutRow h k).branches j)

abbrev batchMap := (batch a.D k.val).subtype
abbrev pairMap := togetherMap a.D a.embedFixed (a.D.context M) v k

def prefixReply := (a.chosenAt M h v z src t k j q ht hq).bind Prod.snd

def batchRep := ((a.spanAt M h v z src t k j q ht hq).getD ⟨[],1⟩).rep.val

def shiftBy := a.batchRep M h v z src t k j q ht hq * a.embedFixed q.rep

theorem projected_shift :
    a.proposal M h v z src t k j q =
      GI.FiniteAlgebra.Dispatch.Result.shift (a.pairMap M v k)
        (a.shiftBy M h v z src t k j q ht hq) (a.prefixReply M h v z src t k j q ht hq) := by
  rw [a.proposal_eq M h v z src t k j q ht hq]
  unfold prefixReply chosenAt suppliedAt shiftBy batchRep spanAt
  unfold GI.LogSquared.Positions.Mixed.Chart.unpack
  split
  · rfl
  · rename_i c he
    have heq : ((a.spanAt M h v z src t k j q ht hq).getD ⟨[],1⟩).rep.val = c.rep.val :=
      congrArg (fun u : Option (GeneratorCoset (batch a.D k.val)) => (u.getD ⟨[],1⟩).rep.val) he
    refine Eq.trans ?_ (congrArg (fun w => GI.FiniteAlgebra.Dispatch.Result.shift
      (a.pairMap M v k) (w * a.embedFixed q.rep) _) heq.symm)
    rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
