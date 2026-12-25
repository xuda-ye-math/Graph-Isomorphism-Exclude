module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationUp

@[expose] public section

/-! # Quotient out all translations of a linearly silent kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
open GI.Vector.Affine
variable {s : Session} {d : Equation s}

variable (d : Equation s) (h : d.silent)
abbrev values := s.rows.map d.f
abbrev U := translations d.ρ d.f d.E.law s.f.ker h

theorem spans : rowSpan (ZMod s.p) d.values = d.U h := by
  have sub : listGroup s.rows ≤ s.f.ker := s.exact_rows.le
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    exact ⟨g,sub (Subgroup.subset_closure hg),rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  have hx : g ∈ listGroup s.rows := s.exact_rows.ge hg
  clear hg
  let T := rowSpan (ZMod s.p) d.values
  change d.f g ∈ T
  unfold listGroup at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact row_mem (List.mem_map_of_mem hx)
  | one => rw [d.ρ.cocycle_one d.f d.E.law]; exact T.zero_mem
  | mul x y _ hy ha hb =>
    rw [translated d.ρ d.f d.E.law _ h x (sub hy)]
    exact T.add_mem ha hb
  | inv x hx ha =>
    have e := translated d.ρ d.f d.E.law _ h x⁻¹ (sub hx)
    rw [inv_mul_cancel,d.ρ.cocycle_one d.f d.E.law] at e
    rw [eq_neg_of_add_eq_zero_left e.symm]
    exact T.neg_mem ha

theorem stable : d.ρ.Stable (d.U h) := by
  have sub (g : s.G) : (d.U h).map (d.ρ.act g) ≤ d.U h := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨g⁻¹*x*g,Subgroup.Normal.conj_mem' inferInstance _ hx _,
      conjugated d.ρ d.f d.E.law _ h g hx⟩
  intro g
  refine le_antisymm (sub g) ?_
  intro x hx
  exact ⟨d.ρ.act g⁻¹ x,sub g⁻¹ ⟨x,hx,rfl⟩,by rw [← d.ρ.act_mul,inv_mul_cancel,d.ρ.act_one]⟩

def modTranslations : Slice d := ⟨d.U h,d.stable h,d.values,d.spans h⟩

theorem still_up : (d.modTranslations h).up.still := by
  intro g hg
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g,hg,rfl⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
