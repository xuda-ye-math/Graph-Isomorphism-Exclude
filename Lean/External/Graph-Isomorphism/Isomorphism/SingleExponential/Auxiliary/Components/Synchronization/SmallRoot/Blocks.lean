module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Cut
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.ChildBound

@[expose] public section

/-!
# The two radical batches at a failed root

For the block test use the first of three parts. Once this test
succeeds the first side fixes every block at the first center.
The center test may therefore use the remaining two parts.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

open GI.Auxiliary.Normalization GI.Position.BudgetTest


namespace RadicalCase

variable {C c : ℕ} {w : Site} {r : Hand} (x : RadicalCase C w r)

abbrev blockSide := firstSides.list x.d x.a x.S.child

theorem blockUnit : Tree.UnitBase (x.blocks firstSides) :=
  Tree.blockDeck_unitBase x.relaxed x.a.q.gens x.a.q.top x.blockSide

theorem blockGroup : (x.blocks firstSides).J = Tree.leafStab x.S.child ⊔
    Cuts.active x.cut.three.parts (Tree.centerStab x.S.child) Parts.first :=
  congrArg (Tree.leafStab x.S.child ⊔ ·) x.first

def blockBatch (n : ¬x.BlockPass firstSides) : IdealBatch x.a r where
  A := x.S.child
  hr := x.hr
  D := x.blocks firstSides
  le := x.blocks_le firstSides
  failed := n
  three := x.cut.three
  d := Parts.first
  pin := Cuts.blocks _ _ _ _ _ _ x.blockUnit (Tree.leafStab_le_centerStab x.S.child) x.blockGroup
  less := by
    rw [Display.domain_size]
    exact Parts.first_smaller _ x.cut.hi

theorem blockPrice (hc : 10*C+14 ≤ c) (n : ¬x.BlockPass firstSides) :
    (x.blockBatch n).Price c :=
  (x.blockBatch n).price hc x.cut.positive x.S.child_bound (x.S.size.le.trans x.b)

variable (s : x.BlockPass firstSides)

theorem joinedGroup : Tree.centerStab (x.joined s) = Tree.centerStab x.S.child :=
  congrArg (x.a.q.side r).labels.stabilizer
    (Tree.liftDemandDet_first_center x.relaxed x.a.q.gens x.a.q.top (x.a.q.localBasis r)
      (x.blocks firstSides) (x.blocks_le firstSides) s x.blockUnit)

theorem fixed : Cuts.active x.cut.three.parts (Tree.centerStab (x.joined s)) Parts.firstᶜᶜ ≤
    Tree.leafStab (x.joined s) := by
  rw [compl_compl,x.joinedGroup s]
  change _ ≤ (x.blocks firstSides).action.stabilizer (Tree.deckBase (x.blocks firstSides))
  rw [Tree.stabilizer_base x.blockUnit,x.blockGroup]
  exact le_sup_right

variable (z : ¬x.BlockSimple s) (n : ¬x.CenterPass s z)

def centerBatch : IdealBatch x.a r where
  A := x.joined s
  hr := z
  D := x.centers s z
  le := le_rfl
  failed := n
  three := x.cut.three
  d := Parts.firstᶜ
  pin := Cuts.centers _ _ _ _ _ _
    (Tree.centerDeck_unitBase (x.again s z) x.a.q.gens x.a.q.top)
    rfl (Tree.leafStab_le_centerStab (x.joined s)) (x.fixed s)
  less := by
    rw [Display.domain_size]
    exact Parts.rest_smaller _ x.cut.lo

theorem centerPrice (hc : 10*C+14 ≤ c) : (x.centerBatch s z n).Price c := by
  have e := Tree.liftDemandDet_size x.relaxed (x.a.q.localBasis r) x.a.q.gens x.a.q.top
    (x.blocks firstSides) (x.blocks_le firstSides) s
  exact (x.centerBatch s z n).price hc x.cut.positive
    ((Tree.blockDeck_size_le x.relaxed x.a.q.gens x.a.q.top x.blockSide).trans x.S.child_bound)
    (e.le.trans (x.S.size.le.trans x.b))

end RadicalCase

variable {c C : ℕ} (hc : 10*C+14 ≤ c)

def blockTable : BlockTable firstSides c C :=
  fun x n => (x.blockBatch n).board (x.blockPrice hc n)

def centerTable : CenterTable firstSides c C :=
  fun x s z n => (x.centerBatch s z n).board (x.centerPrice s z n hc)

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
