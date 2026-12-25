module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkProject
public import Isomorphism.LogSquared.CoordinateRAM.PointLightOrder

@[expose] public section

/-! # Exchange the physical site index and the board rank -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic
namespace PointBoard

theorem indexedRank {a : α → PointBoard} (s : ∀ i, (a i).X) :
    Spectral.At Γ (fun i => (a i).positions) s ↔
      Num Γ (fun i => ((a i).numberAt (s i)).val) := by
  constructor
  · rintro ⟨j,hj,ej⟩
    apply hj.congr
    intro i
    rw [← ej i]
    exact ((a i).place_get _).symm
  intro h
  choose j hj using fun i => List.mem_iff_get.mp ((a i).D.positionOrder.complete (s i))
  refine ⟨j,h.congr ?_,hj⟩
  intro i
  rw [← hj i]
  exact (a i).place_get _

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
