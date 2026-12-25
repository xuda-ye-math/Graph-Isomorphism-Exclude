module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixCosets

@[expose] public section

/-! # Identify the tested subgroup and its actual index bound -/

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

open PrefixRead
namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {l : Reached d} {u : Stored d} (b : l.Hit u)
namespace Hit

theorem left_action (g : l.Eligible u) :
    b.deck.left g = l.allowedAction u g := by
  change a.fullAction (remainingMap a.D a.embedFixed l.k 1 * g.val) = a.fullAction g.val
  rw [map_one,one_mul]

variable (m : (globalHeavy a.D).Frame) (j : Option (Heavy a.A a.w a.u))

abbrev target (l : Reached d) (u : Stored d) :=
  marked a.D (space u) u.left l.k (m,j)

abbrev test (l : Reached d) (u : Stored d) (s : List (l.Eligible u)) :=
  checkRow a.D (l.Eligible u).subtype
    (span_names a.D (space u) l.k.val (spaceAt a.D (space u) u.left l.k))
    (l.Eligible u).subtype_injective s m j

theorem correct (g : l.Eligible u) :
    test m j l u b.gens g = true ↔ g ∈ target m j l u :=
  checkRow_iff a.D (l.Eligible u).subtype
    (span_names a.D (space u) l.k.val (spaceAt a.D (space u) u.left l.k))
    (l.Eligible u).subtype_injective b.gens b.top m j g

theorem price (l : Reached d) (u : Stored d) (hm : (globalHeavy a.D).length m ≤ 4*r) :
    (target m j l u).index ≤ rowCap a.u r :=
  GI.LogSquared.Positions.Mixed.Chart.index a.D (l.Eligible u).subtype
    (span_names a.D (space u) l.k.val (spaceAt a.D (space u) u.left l.k))
    l.k.val (fun g => g.property.1) d.layout l.k.property m hm j

end Hit
end Reached
end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
