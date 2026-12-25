module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Original
public import GIReduce.Auxiliary.SingleExponential.Refinement.Ground

@[expose] public section

/-!
# The initial comparison in the first quotient

The entire quotient is charged at the base level. Both sides
read their matrices directly. The first offset is one, and
the other restores the original target.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Refinement

namespace RegularModel

variable (k : HistoryRAM.Equation) (r : k.Ready)

def ground : Ground k.F (k.residueRing r) (k.residueRing r) where
  V := ⊤
  x := ⟨1,Submodule.mem_top⟩
  read := LinearMap.id
  ambient := k.residueBasis r
  space := fullBasis k r
  residue := k.residueBasis r

abbrev room := (ground k r).ambient.1

abbrev charge := (ground k r).space.1

variable {G : Type} [Group G] (E B : Family k.F G r.1)

def state (a : IndexedBasis k.F (E.map (k.reduction r)).coeff)
    (b : IndexedBasis k.F (B.map (k.reduction r)).coeff) :
    let _ := k.residueFinite r
    GI.Auxiliary.SingleExponential.Refinement.State (ground k r) (k.residueSet r E B)
      (GI.Auxiliary.SingleExponential.Refinement.original E B (k.targetUnit r)) := by
  let _ := k.residueFinite r
  exact {
    P := E.map (k.reduction r)
    R := B.map (k.reduction r)
    invariant := GI.Auxiliary.SingleExponential.Components.Invariant.total _ _
    y := ⟨k.reduction r (k.targetUnit r).val,Submodule.mem_top⟩
    exact := rfl
    link := GI.Auxiliary.SingleExponential.Refinement.first E B (k.targetUnit r)
    right := rfl
    left := rfl
    a := a
    b := b }

end RegularModel

variable {w : Site} (t : w.Prepared) (r : t.Ready)

abbrev baseGround := RegularModel.ground t.equation r

abbrev baseState := RegularModel.state t.equation r (t.firstOnLabels r) (t.secondOnLabels r)
  (t.equation.leftImage r) (t.equation.rightImage r)

theorem base_small : RegularModel.charge t.equation r < w.j.dimension := t.residue_small r

theorem base_room : RegularModel.room t.equation r ≤ w.j.dimension^4 :=
  (t.residue_small r).le.trans (Nat.le_self_pow (by decide) _)

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
