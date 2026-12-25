module

public import Isomorphism.LogSquared.FrameRAM.BandActions
public import Isomorphism.LogSquared.FrameRAM.FactorLinear

@[expose] public section

/-! # Prime measurements of a summand via its split projection -/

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

variable {p n : ℕ} [Fact p.Prime] {Z C : Type} [AddCommGroup Z] [AddCommGroup C]
    [Module (ZMod p) Z] [Module (ZMod p) C]

structure Summand (p : ℕ) [Fact p.Prime] (Z C : Type) [AddCommGroup Z] [AddCommGroup C]
    [Module (ZMod p) Z] [Module (ZMod p) C] where
  pull : Z →ₗ[ZMod p] C
  push : C →ₗ[ZMod p] Z
  back : Function.LeftInverse pull push

namespace Summand
variable (s : Summand p Z C) (b : Basis (Fin n) (ZMod p) Z)

def probes : Coordinates (ZMod p) C where
  gens := (axes b).gens.map s.pull
  tests := (axes b).tests.map fun f => f.comp s.push
  spans := by
    rw [Coordinates.rowSpan_image,(axes b).spans,Submodule.map_top,LinearMap.range_eq_top]
    exact s.back.surjective
  separates x h := by
    apply s.back.injective
    rw [map_zero]
    exact (axes b).separates _ fun f hf => h _ (List.mem_map.mpr ⟨f,hf,rfl⟩)

theorem measured (v : C) : row (s.probes b).tests v = vector b (s.push v) := by
  simp only [vector,row,values,probes,List.map_map,Function.comp_def]
  rfl

theorem measuredList (xs : List C) :
    rows (s.probes b).tests xs = matrix b (xs.map s.push) := by
  rw [matrix,Elimination.rows,Elimination.rows,List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,values,probes,List.map_map,Function.comp_def]
  rfl

abbrev idempotent := s.push.comp s.pull

theorem images : rows (s.probes b).tests (s.probes b).gens = columns b b s.idempotent := by
  rw [measuredList,probes,List.map_map]
  rfl

end Summand
end Multiplicity

end GI.LogSquared.FrameRAM
end
