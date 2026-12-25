module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsLayer

@[expose] public section

/-! # A complete top-down flag of subspace comparisons -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Rows
variable {w : Route} {s : Source w} {d : Equation s} (r : Rows d)
section
variable (d : Equation s) (j : ℕ)
def floor : (d.layer j).up.Slice where
  U := d.imageAt j
  stable := d.image_stable j
  rows := (d.layers (j+1)).map (d.level j).mkQ
  spans := row_span_map _ _

theorem quiet : Quiet (floor d j) := by
  rintro g hg _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.eq (d.level j)).mpr (d.fixed j x hx g hg)

end
theorem descends (j : ℕ) : (r.up (d.layer j)).high (floor d j) = r.high (d.layer (j+1)) := by
  ext g
  change ((rowSpan (ZMod w.p) (r.xs.map (d.level j).mkQ) ⊔ d.imageAt j).map
    ((d.ρ.quotient (d.level j) (d.normal j)).act g) =
    rowSpan (ZMod w.p) (r.ys.map (d.level j).mkQ) ⊔ d.imageAt j) ↔
      d.ρ.subspaces.act (r.X ⊔ d.level (j+1)) g = r.Y ⊔ d.level (j+1)
  rw [Equation.imageAt,row_span_map,row_span_map,← Submodule.map_sup,← Submodule.map_sup,
    ← Submodule.map_comp,
    show ((d.ρ.quotient (d.level j) (d.normal j)).act g).comp (d.level j).mkQ =
      (d.level j).mkQ.comp (d.ρ.act g) from rfl,Submodule.map_comp,
    ← (Submodule.comap_injective_of_surjective (d.level j).mkQ_surjective).eq_iff,
    Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.ker_mkQ]
  change d.ρ.subspaces.act (r.X ⊔ d.level (j+1)) g ⊔ d.level j =
    (r.Y ⊔ d.level (j+1)) ⊔ d.level j ↔ _
  have le : d.level j ≤ d.ρ.subspaces.act (r.X ⊔ d.level (j+1)) g :=
    (d.normal j g).ge.trans (Submodule.map_mono ((d.nested j).trans le_sup_right))
  rw [sup_eq_left.mpr le,sup_eq_left.mpr ((d.nested j).trans le_sup_right)]

theorem start_eq (hp : IsPGroup w.p s.f.ker) : r.high (d.layer d.n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  change d.ρ.subspaces.act (r.X ⊔ d.level d.n) g = r.Y ⊔ d.level d.n
  rw [d.top hp,sup_top_eq,sup_top_eq,LinearRight.subspaces_act,d.ρ.act_top]

theorem end_eq : r.high (d.layer 0) = r.hit := by
  ext g
  change d.ρ.subspaces.act (r.X ⊔ d.level 0) g = r.Y ⊔ d.level 0 ↔ _
  rw [d.bottom,sup_bot_eq,sup_bot_eq]
  rfl

end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
