module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockAnchor

@[expose] public section

/-! # Simultaneously require all light anchors to be idle -/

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

def quiet (a : PointBoard) (g : a.D.lifted.ambient) :=
  ∀ k : a.LightSite, a.idleAt g k.val

theorem quiet_iff (a : PointBoard) (g : a.D.lifted.ambient) :
    (∀ j : Fin a.lights.length, a.idleAt g (a.lights.get j).val) ↔ a.quiet g := by
  constructor
  · intro f k
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (a.lightPlaces.full k)
    exact f j
  · exact fun h j => h _

theorem Names.quietRead (h : Names Γ x) (g : ∀ i, (x i).D.lifted.ambient)
    (hg : Scan.Table Γ (fun i => (x i).fullAction (g i))) :
    Num Γ (fun i => bit ((x i).quiet (g i))) := by
  let n := fun i => (x i).lights.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := (h.toLengths.pull inc).idle (fun z => g z.1) (hg.liftFin n)
    (fun z => ((x z.1).lights.get z.2).val) h.lightList.entries
  exact (bit_forall (q := fun i j => (x i).idleAt (g i) ((x i).lights.get j).val)
    h.lightList.count t).congr fun i => congrArg bit (propext ((x i).quiet_iff (g i)))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
