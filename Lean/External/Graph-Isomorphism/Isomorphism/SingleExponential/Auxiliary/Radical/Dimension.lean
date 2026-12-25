module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Level

@[expose] public section

/-!
# The total dimension of the layer comparison

The base lies in the first semisimple quotient. The translation
space is a quotient of a power contained in its kernel. Their
dimensions therefore sum to at most the original dimension.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

theorem layer_dimension {F M : Type*} [Field F] [Ring M] [Algebra F M]
    [Module.Finite F M] (L : Layer F M) :
    finrank F L.base + finrank F L.V ≤ finrank F M := by
  let π := (bar (M := M) F).toLinearMap
  have onto : Function.Surjective π := bar_surjective (F := F)
  let _ := Module.Finite.of_surjective π onto
  have e : finrank F L.base ≤ finrank F π.range := by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top]
    exact L.base.toSubmodule.finrank_le
  have hu : L.U ≤ π.ker := fun _ hx => (bar_zero (F := F)).mpr (L.deep hx)
  have hv : finrank F L.V ≤ finrank F π.ker :=
    (Submodule.finrank_quotient_le L.Z).trans (Submodule.finrank_mono hu)
  exact (Nat.add_le_add e hv).trans_eq (LinearMap.finrank_range_add_finrank_ker π)

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

theorem layer_size : (k.baseBasis r j).1 + (k.layerBasis r j).1 ≤ r.2.val.current.1 := by
  let _ := Module.Finite.of_basis (k.current r)
  have h := layer_dimension (k.stage r j)
  rw [finrank_eq_card_basis (k.baseBasis r j).2,finrank_eq_card_basis (k.layerBasis r j).2,
    finrank_eq_card_basis (k.current r),Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem layer_limit : (k.baseBasis r j).1 + (k.layerBasis r j).1 ≤ k.t :=
  (k.layer_size r j).trans r.2.val.width

end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
