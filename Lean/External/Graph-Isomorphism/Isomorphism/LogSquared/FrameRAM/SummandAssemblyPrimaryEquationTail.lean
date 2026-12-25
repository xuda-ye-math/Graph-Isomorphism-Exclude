module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationCorrections
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryEquationRestrict

@[expose] public section

/-! # Keep the entire translation kernel when passing to the quotient stabilizer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {w : Route} {s : Source w} {d : Equation s}
variable (d : Equation s) (c : GeneratorCoset s.G) (h : d.silent)

include h in
theorem tail_silent : (d.tail c).silent := by
  intro g hg
  exact h (g : Tail.group c).val hg

theorem tail_full (hc : answers (some c) = (d.modTranslations h).up.fibre) :
    s.f.ker ≤ Tail.group c := by
  intro g hg
  let a := (d.modTranslations h).up
  have r : c.rep ∈ a.fibre := by
    rw [show a.fibre = answers (some c) from hc.symm]
    change c.rep*c.rep⁻¹ ∈ listGroup c.generators
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  have q : g*c.rep ∈ a.fibre := by
    change a.f (g*c.rep) = a.y
    rw [show a.f (g*c.rep) = a.ρ.act c.rep (a.f g) + a.f c.rep from a.E.law _ _,
      show a.f g = 0 from d.still_up h g hg,map_zero,zero_add]
    exact r
  rw [show a.fibre = answers (some c) from hc.symm] at q
  exact (mul_mem_rightSet _ _ _).mp q

theorem tail_image (hc : answers (some c) = (d.modTranslations h).up.fibre)
    (v : d.V) (hv : v ∈ d.U h) : v ∈ (d.tail c).U (d.tail_silent c h) := by
  obtain ⟨g,hg,rfl⟩ := hv
  exact ⟨(⟨g,d.tail_full c h hc hg⟩ : Tail.group c),hg,rfl⟩

theorem tail_correct (hc : answers (some c) = (d.modTranslations h).up.fibre) :
    answers (d.tail c).corrected = s.back c ⁻¹' d.fibre := by
  refine Eq.trans ((d.tail c).corrected_exact (d.tail_silent c h) ?_ ?_) (d.tail_eq c)
  · intro g
    exact d.tail_image c h hc _ (tail_values c (d.modTranslations h) hc g)
  exact d.tail_image c h hc _ (tail_target c (d.modTranslations h) hc)
end Equation
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
