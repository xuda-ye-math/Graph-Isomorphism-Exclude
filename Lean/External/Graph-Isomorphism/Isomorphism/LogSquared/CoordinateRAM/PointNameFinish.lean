module

public import GIReduce.LogSquared.Positions.ChartNode
public import Isomorphism.LogSquared.CoordinateRAM.PointNameMerge

@[expose] public section

/-! # Keep the exact generators selected by the faithful chart compression -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.RAM.First.Affine.Chart

variable (a : PointBoard)

attribute [local instance] pointType ambientEq

abbrev fullDomain := domain a.D a.upper.subtype a.upper.subtype_injective

def round [Fintype a.I] (solve : a.BranchAnswers) :=
  retain a.fullDomain.ρ a.fullDomain.points (a.joinedReply solve)

theorem Names.finish [∀ i, Fintype (x i).I] (h : Names Γ x)
    (solve : ∀ i, (x i).BranchAnswers)
    (v : Word Γ (fun i => Solvable.reply (x i).faithfulAction ((x i).joinedReply (solve i)))) :
    Word Γ (fun i => Solvable.reply (x i).faithfulAction ((x i).round (solve i))) := by
  exact keepReply (fun i => (x i).faithfulAction) (fun i => (x i).upper_injective)
    (fun i => (x i).fullDomain.ρ) (fun i => (x i).fullDomain.faithful)
    (fun i => (x i).fullDomain.points) (fun i => (x i).fullDomain.covers)
    (fun i => (x i).joinedReply (solve i)) h.total v

def initialList (h : Fintype.card a.X ≤ a.u) : List a.fixedGroup :=
  let _ := a.upper_finite
  initial a.D a.upper.subtype a.sources a.sources_top h

theorem initialOrder (h : Fintype.card a.X ≤ a.u) :
    (a.initialList h).map a.stabilizerAction = a.stabilizers.map a.faithfulAction := by
  simp only [initialList,initial,List.map_pmap,stabilizerAction,MonoidHom.comp_apply,
    Subgroup.coe_subtype,stabilizers]
  simp

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
