module

public import GIReduce.LogSquared.Positions.BlockValueOrigin
public import Isomorphism.LogSquared.FrameRAM.DifferenceChoose

@[expose] public section

/-! # Compute the shift between the two aligned splittings on the generator -/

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
namespace Data
variable (d : Data M)


abbrev matched (M : Layer A (ZMod p) G) (c : GeneratorCoset G) :=
  c.solutions = {g | M.action.move (contact M) g = M.right ⊓ M.band}

variable (c : GeneratorCoset G) (hc : matched M c)


abbrev lifts := (M.action.restrict (Tail.group c)).lifts (factor M)
  (M.action.source_fixed c hc) (M.action.stable_restrict _ M.stable)

abbrev start := origin (factor M) (X := M.left) ⟨M.aligned,rfl⟩
abbrev goal := origin (factor M) (M.action.aligned M.stable c hc M.aligned')
abbrev shiftedPoint := M.action.act c.rep⁻¹ M.target

theorem start_on : (start (M := M)).lift originPoint = (contact M).mkQ M.point :=
  origin_on _ _ (M.cyclic.symm ▸ Submodule.mem_span_singleton_self _)

abbrev shift := Lifts.shift (goal c hc) start

include d in
theorem shift_eq :
    entry (shift c hc) =
      (contact M).mkQ (d.choose (shiftedPoint (M := M) c) originPoint •
        shiftedPoint (M := M) c) - (contact M).mkQ M.point := by
  let y := shiftedPoint (M := M) c
  have he := M.action.cyclic_move M.cyclic' c.rep⁻¹
  have hy := M.action.aligned M.stable c hc M.aligned'
  have hm : y ∈ M.action.move M.right c.rep⁻¹ := he.symm ▸ Submodule.mem_span_singleton_self _
  change (goal c hc).lift originPoint - start.lift originPoint = _
  rw [start_on]
  exact congrArg (fun z => z - (contact M).mkQ M.point)
    (origin_value _ hy hm _ (d.choose_eq y originPoint hy.sum he))

end Data
end Bands

end GI.LogSquared.FrameRAM
end
