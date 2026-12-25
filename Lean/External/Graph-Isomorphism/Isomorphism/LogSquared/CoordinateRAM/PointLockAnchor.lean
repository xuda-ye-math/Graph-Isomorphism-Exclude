module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRender

@[expose] public section

/-! # Test the outer and base components simultaneously at a named site -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

variable (a : PointBoard)

def idleAt (g : a.D.lifted.ambient) (i : a.X) : Prop :=
  g.val.outer i = i ∧ g.val.base i = 1

theorem idleAt_iff (g : a.D.lifted.ambient) (i : a.X) :
    ((a.fullAction g)⁻¹ (a.firstIndex (a.numberAt i))).val =
      (a.firstIndex (a.numberAt i)).val ↔ a.idleAt g i := by
  have h := a.compare_first (a.numberAt i) g 1
  rw [map_one,inv_one,Equiv.Perm.one_apply,RightAction.act_one] at h
  rw [h,show Ordered.slot a.places (a.numberAt i) = i from
    (Ordered.number a.places).symm_apply_apply i,← a.D.lifted.embed_injective.eq_iff,
    Layout.identityPoint_apply]
  change (g.val.outer⁻¹ i,g.val.base i) = (i,1) ↔ _
  rw [Prod.mk.injEq,Equiv.Perm.inv_eq_iff_eq,eq_comm (a := i)]
  rfl

theorem Lengths.idle (h : Lengths Γ x) (g : ∀ i, (x i).D.lifted.ambient)
    (hg : Scan.Table Γ (fun i => (x i).fullAction (g i)))
    (k : ∀ i, (x i).X) (hk : Num Γ (fun i => ((x i).numberAt (k i)).val)) :
    Num Γ (fun i => bit ((x i).idleAt (g i) (k i))) := by
  let p := fun i => (x i).firstIndex ((x i).numberAt (k i))
  have u := h.first (fun i => (x i).numberAt (k i)) hk
  exact (bit_eq_num ((hg.inv h.total).apply (j := p) u) u).congr
    fun i => congrArg bit (propext ((x i).idleAt_iff (g i) (k i)))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
