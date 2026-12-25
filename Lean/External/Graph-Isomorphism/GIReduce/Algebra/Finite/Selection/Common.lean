module

public import GIReduce.Algebra.Finite.Selection.Frobenius
public import GIReduce.Algebra.Finite.Transport.Choice
public import GITheory.Algebra.Finite.Solvable.Common

@[expose] public section

/-!
# An invariant cut from a failed reducedness test

The equations apply each Frobenius-kernel row to a vector and then
each coordinate probe to the output. Linearity in the operator extends
the resulting equalities to the entire Frobenius kernel.
-/

namespace GI.FiniteAlgebra

open Module
open scoped IsMulCommutative

namespace Solvable

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {B : Subalgebra (ZMod p) (End (ZMod p) V)} [IsMulCommutative B]
    (a : Coordinates (ZMod p) V) (d : Coordinates (ZMod p) B)

def commonTests : List (V → ZMod p) :=
  (nilRows d ×ˢ a.tests).map fun (t : B × (V →ₗ[ZMod p] ZMod p)) => ⇑(t.2.comp t.1.val)

def commonRows := kernelRows a.gens (commonTests a d)

theorem common_lengths :
    (commonTests a d).length = d.gens.length * a.tests.length ∧
      (commonRows a d).length = a.gens.length := by
  rw [commonTests,List.length_map,List.length_product,nilRows,d.nullRows_length,
    commonRows,kernelRows_length]
  exact ⟨rfl,rfl⟩

theorem common_exact : rowSpan (ZMod p) (commonRows a d) = common B p := by
  have h (f : V → ZMod p) (hf : f ∈ commonTests a d) : LinearOnSpace ⊤ f := by
    obtain ⟨⟨b,c⟩,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap (c.comp b.val) _
  ext v
  rw [commonRows,kernelRows_correct h le_top,a.spans,and_iff_right Submodule.mem_top]
  constructor
  · intro hv b hb
    let t := (LinearMap.applyₗ (R := ZMod p) (M₂ := V) v).comp B.val.toLinearMap
    have he : rowSpan (ZMod p) (nilRows d) ≤ t.ker := by
      apply Submodule.span_le.mpr
      intro x hx
      exact a.separates (x.val v) fun c hc =>
        hv _ (List.mem_map.mpr ⟨(x,c),List.mem_product.mpr ⟨hx,hc⟩,rfl⟩)
    exact he ((nilRows_exact d b).mpr hb)
  · intro hv f hf
    obtain ⟨⟨b,c⟩,ht,rfl⟩ := List.mem_map.mp hf
    have hb := hv b ((nilRows_exact d b).mp (row_mem (List.mem_product.mp ht).1))
    exact (congrArg c hb).trans (map_zero c)

end Solvable

namespace Dispatch.Frame

open Solvable

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] (N : Frame p P)
    {B : Subalgebra (ZMod p) (End (ZMod p) N.V)} [IsMulCommutative B]
    (d : Coordinates (ZMod p) B)

def nilCut (hn : 0 < N.dimension) (h : N.action.Normalizes B)
    (ht : ¬ reducedTest d) : N.Cut where
  rows := commonRows N.coords d
  stable := by rw [common_exact]; exact common_stable B p N.action h
  nonzero := by
    have := N.dimension_pos_iff.mp hn
    rw [common_exact]
    exact common_nonzero B p
  proper := by
    rw [common_exact]
    exact common_proper B p (fun hr => ht ((reducedTest_iff d).mpr hr))

end Dispatch.Frame
end GI.FiniteAlgebra
