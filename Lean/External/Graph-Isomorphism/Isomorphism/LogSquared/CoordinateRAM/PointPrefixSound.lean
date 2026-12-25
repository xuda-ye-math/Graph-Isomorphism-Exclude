module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixActual

@[expose] public section

/-! # Coverage and membership for actual unmarked prefix searches -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed
namespace Reached

variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {l : Reached d} {u : Stored d} (b : l.Hit u)

open PrefixRead GI.LogSquared.Models

namespace Hit

theorem covered (m : (globalHeavy a.D).Frame) (hm : (globalHeavy a.D).length m ≤ 4*r)
    (w : l.Eligible u) :
    ∃ y ∈ b.rows.reps m none, b.rows.member m (y⁻¹ * w) = true := by
  obtain ⟨y,hy,ht⟩ := (representatives_spec a.D (space u) u.left l.k b.gens b.top d.layout
    (m,none) ((marks_iff a.D r m none).mpr hm)).2 w
  dsimp only [rows,GI.LogSquared.Positions.Mixed.Chart.data]
  refine ⟨y,hy,?_⟩
  exact (checkRow_iff a.D (l.Eligible u).subtype
    (span_names a.D (space u) l.k.val (spaceAt a.D (space u) u.left l.k))
    (l.Eligible u).subtype_injective b.gens b.top m none _).mpr ht

theorem deckSound : b.deck.Sound where
  unique := Roster.stamp_inj (frameVectors a.D (Main a.D).subtype (main_names a.D))
    (frameForms a.D (Main a.D).subtype (main_names a.D))
  frames m := GI.LogSquared.Positions.Named.Catalogue.frames_iff (roster a.D (Main a.D).subtype (main_names a.D))
    (4*r) m
  covers := b.covered

end Hit
end Reached
end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
