module

public import Isomorphism.LogSquared.FrameRAM.ColumnBasis

@[expose] public section

/-! # Ordered comparison bases and the actual rank of a band component -/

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
    (P : Presentation p M.action.twist N)


variable {n : ℕ} (b : Basis (Fin n) (ZMod p) (Motion.band M)) (j : Fin P.n)
attribute [local instance] via tower

variable (X : Submodule A (Motion.band M)) (xs : List (Motion.band M))
    (hs : rowSpan (ZMod p) xs = X.restrictScalars (ZMod p))
local notation "R" => realizeOn M P b
local notation "f" => coord P.D.K P.d (Motion.band M) j b
local notation "s" => split (p := p) P.D.K P.d (Motion.band M) j

include hs in
theorem spans :
    rowSpan (P.D.K j) ((xs.map (s).pull).map (f)) =
      Blocks.columns ((R).chunk j X) 0 := by
  rw [List.map_map]
  exact ColumnRows.span (R) j X xs hs

include hs in
theorem size :
    (ExtensionRows.select (P.D.K j) (xs.map (s).pull)).length = (R).rank j X :=
  ColumnRows.length (f) _ (spans M P b j X xs hs)

def frameBasis {r : ℕ} (e : (R).rank j X = r) :
    Basis (Fin r) (P.D.K j) (Blocks.columns ((R).chunk j X) 0) :=
  ColumnRows.sized (f) _ (spans M P b j X xs hs) e

theorem frameBasis_apply {r : ℕ} (e : (R).rank j X = r) (i : Fin r) :
    (frameBasis M P b j X xs hs e i).val =
      (f) ((ExtensionRows.select (P.D.K j) (xs.map (s).pull)).get
        (i.cast ((size M P b j X xs hs).trans e).symm)) :=
  ColumnRows.sized_apply (f) _ (spans M P b j X xs hs) e i

end Multiplicity

end GI.LogSquared.FrameRAM
end
