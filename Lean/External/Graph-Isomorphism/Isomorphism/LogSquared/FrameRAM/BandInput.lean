module

public import Isomorphism.LogSquared.FrameRAM.GradeTable
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber

@[expose] public section

/-! # Prime spanning lists for the two cyclic modules and the common radical -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}

structure Data (M : Layer A (ZMod p) G) where
  m : ℕ
  n : ℕ
  algebra : Basis (Fin m) (ZMod p) A
  base : Basis (Fin n) (ZMod p) M.W
  jac : List A
  radical : rowSpan (ZMod p) jac = (Ring.jacobson A).restrictScalars (ZMod p)
  rows : List M.W
  spans : rowSpan (ZMod p) rows = M.band.restrictScalars (ZMod p)

namespace Data
variable (d : Data M)

abbrev products := Powers.images d.jac (axes d.base).gens

theorem products_span :
    rowSpan (ZMod p) d.products = (Sections.radical A M.W).restrictScalars (ZMod p) :=
  Powers.span d.jac _ ⊤ d.radical (axes d.base).spans

def evaluate (x : M.W) : A →ₗ[ZMod p] M.W :=
  let act : A →ₐ[ZMod p] End (ZMod p) M.W := Algebra.lsmul (ZMod p) (ZMod p) M.W
  (LinearMap.applyₗ (R := ZMod p) (M₂ := M.W) x).comp act.toLinearMap

abbrev cyclic (x : M.W) := (axes d.algebra).gens.map (evaluate (M := M) x)

theorem cyclic_span (x : M.W) :
    rowSpan (ZMod p) (d.cyclic x) = (Submodule.span A {x}).restrictScalars (ZMod p) := by
  rw [cyclic,row_span_map,(axes d.algebra).spans,Submodule.map_top]
  ext y
  exact (Submodule.mem_span_singleton (R := A) (x := y) (y := x)).symm

end Data
end Bands

end GI.LogSquared.FrameRAM
end
