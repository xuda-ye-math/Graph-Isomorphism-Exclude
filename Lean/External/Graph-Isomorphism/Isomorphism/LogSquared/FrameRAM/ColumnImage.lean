module

public import Isomorphism.LogSquared.FrameRAM.AdjustCompute

@[expose] public section

/-! # The first columns of prime generators span the local comparison space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnRows
open Blocks Blocks.Motion
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (j : Fin P.n)

def leading : Z →ₗ[ZMod p] (Fin (R.copies j) → P.D.K j) where
  toFun z := (R.coord z j).col 0
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

variable [Algebra (ZMod p) A] [IsScalarTower (ZMod p) A Z]
    (X : Submodule A Z) (xs : List Z) (hs : rowSpan (ZMod p) xs = X.restrictScalars (ZMod p))
include hs

theorem span :
    rowSpan (P.D.K j) (xs.map (leading R j)) = Blocks.columns (R.chunk j X) 0 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have h : R.coord x j ∈ R.chunk j X := ⟨x,hs.le (row_mem hx),rfl⟩
    exact (array_iff (R.invariant j X) 0 _).mp h 0
  · intro v hv
    obtain ⟨x,hx,he⟩ := (show Blocks.place 0 v ∈ R.chunk j X from hv)
    have hx' : leading R j x = v :=
      (congrArg (fun M => Matrix.col M 0) he).trans (col_place _ _)
    apply Submodule.span_le_restrictScalars (ZMod p) (P.D.K j) _
    change v ∈ rowSpan (ZMod p) (xs.map (leading R j))
    rw [row_span_map,hs]
    exact ⟨x,hx,hx'⟩

theorem moved (g : G) :
    rowSpan (ZMod p) (xs.map (U.act g)) = (U.move X g).restrictScalars (ZMod p) := by
  change rowSpan (ZMod p) (xs.map (U.act g).toLinearMap) = _
  rw [row_span_map,hs]
  rfl

end ColumnRows

end GI.LogSquared.FrameRAM
end
