module

public import Isomorphism.LogSquared.FrameRAM.BandProjection

@[expose] public section

/-! # A displayed prime basis of the band after quotienting by the common cut -/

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

abbrev space (M : Layer A (ZMod p) G) :
    Submodule (ZMod p) (M.W ⧸ (Sections.cut M.band).restrictScalars (ZMod p)) :=
  (Motion.band M).restrictScalars (ZMod p)

abbrev basis := (explicitBasis d.quotient (space M) d.bandRows d.band_span).2

theorem inside {x : M.W} {X : Submodule A M.W} (h : X = Submodule.span A {x}) :
    rowSpan (ZMod p) (d.points x) ≤ space M := by
  rw [points_span d h]
  exact (Submodule.restrictScalars_le _).mpr (Submodule.map_mono inf_le_right)

def within (X : Submodule A M.W) (x : M.W) (h : X = Submodule.span A {x}) :
    List (space M) :=
  (d.points x).pmap (P := fun y => y ∈ space M) (fun v hv => ⟨v,hv⟩)
    (fun _ hy => d.inside h (row_mem hy))

theorem within_map (X : Submodule A M.W) (x : M.W) (h : X = Submodule.span A {x}) :
    (d.within X x h).map (space M).subtype = d.points x := by
  erw [within,List.map_pmap]
  exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)

theorem within_span (X : Submodule A M.W) (x : M.W) (h : X = Submodule.span A {x}) :
    rowSpan (ZMod p) (d.within X x h) = (Motion.piece M X).restrictScalars (ZMod p) := by
  apply Submodule.map_injective_of_injective (space M).subtype_injective
  erw [← row_span_map,within_map,d.points_span h]
  have z : Sections.slice M.band X ≤ Motion.band M := Submodule.map_mono inf_le_right
  exact (Sections.ambient ((Submodule.restrictScalars_le (ZMod p)).mpr z)).symm

end Data
end Bands

end GI.LogSquared.FrameRAM
end
