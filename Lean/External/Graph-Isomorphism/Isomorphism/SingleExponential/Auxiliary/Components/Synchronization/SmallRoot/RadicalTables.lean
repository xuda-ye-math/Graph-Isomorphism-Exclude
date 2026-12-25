module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Blocks

@[expose] public section

/-!
# Physical failed block and center tests

Both branches have a single batch of smaller jobs. Their continuations
apply the small table solver to obtain a proper restriction. Only the
semisimple case remains a parameter of this construction.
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


variable {c C : ℕ} (hc : 10*C+14 ≤ c)

theorem blockTable_renders : BlockTable.Renders (blockTable hc) := by
  intro α Γ w f r x n h
  have v : IdealBatch.Shown Γ (fun i => (x i).blockBatch (n i)) :=
    ⟨h.child,RadicalCase.blocksDisplay firstSides_renders h,h.domain Parts.first,
      h.domain Parts.firstᶜ,h.input.frame.budget⟩
  exact v.visible (fun i => (x i).blockPrice hc (n i))

theorem centerTable_renders : CenterTable.Renders (centerTable hc) := by
  intro α Γ w f r x s z n h
  have b := RadicalCase.againListed firstSides_renders h s z
  have v : IdealBatch.Shown Γ (fun i => (x i).centerBatch (s i) (z i) (n i)) :=
    ⟨RadicalCase.joinedListed firstSides_renders h s,
      Synchronization.SmallRoot.centerDeckDisplay b,
      h.domain Parts.firstᶜ,h.domain Parts.firstᶜᶜ,h.input.frame.budget⟩
  exact v.visible (fun i => (x i).centerPrice (s i) (z i) (n i) hc)

def SmallFailed.fromPencils (k : Pencils c C) : SmallFailed c C :=
  SmallFailed.tabled k (blockTable hc) (centerTable hc)

theorem SmallFailed.fromPencils_renders {k : Pencils c C} (hk : k.Renders) :
    SmallFailed.Renders (SmallFailed.fromPencils hc k) :=
  SmallFailed.tabled_renders hk (blockTable_renders hc) (centerTable_renders hc)

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
