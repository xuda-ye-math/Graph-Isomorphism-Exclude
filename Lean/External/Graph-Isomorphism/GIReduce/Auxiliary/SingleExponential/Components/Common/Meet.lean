module

public import GIReduce.Auxiliary.SingleExponential.Components.Common.Test
public import GIReduce.Auxiliary.Common.Preimage

@[expose] public section

/-!
# Intersecting a family of subspaces in common coordinates

For each source row reduce it modulo every subspace, then concatenate
the residual coordinates in product order. The common kernel is the
full intersection. There is just one final elimination on the source.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches MulOpposite Module

variable {p : ℕ} [Fact p.Prime] {C : Type} [Ring C] [Algebra (ZMod p) C]
    {m : ℕ} (b : Basis (Fin m) (ZMod p) C)

variable {n : ℕ} (S : Fin n → Submodule (ZMod p) C)

def residual (i : Fin n) :=
  reduceRows (rows b (S i)) (Coordinates.fromBasis b).tests

def tests : List (C →ₗ[ZMod p] ZMod p) :=
  (List.finRange n ×ˢ (Coordinates.fromBasis b).tests).map fun t =>
    t.2.comp (residual b S t.1)

def stacked : List C :=
  kernelRows (Coordinates.fromBasis b).gens ((tests b S).map DFunLike.coe)

theorem test_zero (x : C) :
    (∀ f ∈ (tests b S).map DFunLike.coe, f x = 0) ↔ ∀ i, x ∈ S i := by
  have e (i) : x ∈ S i ↔ residual b S i x = 0 := by
    rw [residual,GI.FiniteAlgebra.Transport.reduceRows_iff,rows_span]
  constructor
  · intro h i
    apply (e i).mpr
    apply (Coordinates.fromBasis b).separates
    intro f hf
    exact h _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_product.mpr
      ⟨List.mem_finRange i,hf⟩)))
  · intro h f hf
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    obtain ⟨⟨i,w⟩,_,rfl⟩ := List.mem_map.mp ht
    exact (congrArg w ((e i).mp (h i))).trans (map_zero w)

theorem stacked_span : rowSpan (ZMod p) (stacked b S) = ⨅ i, S i := by
  have h (f : C → ZMod p) (hf : f ∈ (tests b S).map DFunLike.coe) :
      LinearOnSpace ⊤ f := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  ext x
  rw [stacked,kernelRows_correct h le_top,(Coordinates.fromBasis b).spans,
    Submodule.mem_iInf,test_zero]
  exact and_iff_right Submodule.mem_top

end GI.Auxiliary.SingleExponential.Components.Common
