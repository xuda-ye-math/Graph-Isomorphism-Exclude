module

public import GIReduce.LogSquared.Positions.TreePassiveRoundOrderInputs

@[expose] public section

/-!
# Reduce the local setup to twisted row coordinates and faithful intersections
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

open Batch Coupling Blocks.Phases GI.LogSquared.Coordinates
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite indexEq

variable (v : Instance p Y z)
local notation "marking" => named v.P.L v.q.incl
local notation "passive" => perm v.q.incl
local notation "tuple" => label v.q.incl
local notation "coherent" => labeled v.P.L v.q.incl v.q.injective
local notation "factored" => through v.P.L v.q.incl

attribute [local instance] Instance.eqGroup Instance.prime Instance.scalar
  Instance.finiteSpace Instance.vectors Instance.vecEq Instance.forms Instance.formEq Instance.fields
local notation "grp" => v.q.H
local notation "ctx" => v.q.task
local notation "lhsV" => v.q.x
local notation "rhsV" => v.q.y
local notation "gens" => v.q.seeds.entries
local notation "genAll" => v.q.seeds.top
local notation "origin" => source marking (RightAction.toPerm passive) tuple coherent

abbrev PanelCoordinates (U : Bases v) :=
  letI := Bases.eqField v U
         ∀ (B : Finset v.P.I)
          (q : Success ctx (corrected marking (passive).toPerm tuple coherent B ctx) lhsV rhsV)
          (i : Batch.Index marking B z.t Test.familyCap) (g : origin B ctx lhsV),
          orderedCoords marking passive tuple v.domain gens genAll B coherent ctx U.space
            v.P.u v.P.size lhsV rhsV z.t Test.familyCap i factored U.field U.coeff q g

attribute [local instance] Instance.finite_source

def localSetup (M : Meets) (U : Bases v) (g : PanelCoordinates v U) : Setup v where
  U := U
  data := by
    letI := Bases.eqField v U
    intro B q i r
    exact supplyOrdered marking passive tuple v.domain gens genAll B coherent ctx U.space
      v.P.u v.P.size lhsV rhsV z.t Test.familyCap i factored U.field U.coeff q r M (g B q i r)
  meet B := M (v.domain.restrict (origin B ctx lhsV))
  intersect := M v.domain
  eqSub _ := Classical.typeDecidableEq _
  pick _ := sylowChoices _

def localRoutines (D : Setup v) : D.Routines v := fun _ => normalizerLists _ _

abbrev CoordinateWork (p : ℕ) [Fact p.Prime] :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits} (w : Instance p Y z),
    0 < w.d → ∀ U : Bases w, PanelCoordinates w U

def coordinateWork (M : Meets) (W : CoordinateWork p) : PanelWork p := by
  intro Y _ _ z w hp
  let D := localSetup w M (panelBases w) (W w hp (panelBases w))
  exact ⟨D,localRoutines w D⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

