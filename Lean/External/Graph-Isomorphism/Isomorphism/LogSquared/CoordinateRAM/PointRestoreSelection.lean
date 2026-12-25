module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreSurface

@[expose] public section

/-! # Compute the solvable list on both blocks and return the ordered suffix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates
open GI.Position.Equalizer GI.RAM.ShortRead GI.RAM.QuarticProjection
attribute [local instance] pointType

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    {S : α → Type} [∀ i, Group (S i)] [∀ i, DecidableEq (S i)]
    (η : ∀ i, S i →* (x i).D.lifted.ambient) (hi : ∀ i, Function.Injective (η i))

abbrev descent (a : PointBoard) [Fintype a.I] {r : ℕ}
    (h : LinearLayout a.A a.w a.u r a.p) {H : Type} [Group H] [DecidableEq H]
    (η : H →* a.D.lifted.ambient) (hi : Function.Injective η) (s : List H) :=
  (positioned a.D η hi).solution (placed_injective a.D η hi) a.D.positionOrder.positions
    a.D.positionOrder.complete (placed_size a.D η h) s

variable (d : Lengths Γ x)
    (B : ∃ n, Num Γ n ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ n i)
    (W : ∃ m, Num Γ m ∧ ∀ i, 2 ^ (r i ^ 2) ≤ m i)
    (r0 : Num Γ r)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map
      (fun k => ((x i).ordered.symm ((x i).D.lifted.identityPoint k)).val))))
include d B W r0 U

theorem descend (s : ∀ i, List (S i))
    (hs : PermList Γ (fun i => (s i).map ((x i).fullAction.comp (η i)))) :
    PermList Γ (fun i => (descent (x i) (h i) (η i) (hi i) (s i)).map
      ((x i).fullAction.comp (η i))) := by
  have ready : SelectionRAM.Known Γ (fun i => pass (x i) (h i) (η i) (hi i) (s i)) :=
    ⟨surface h η hi d B W r0 U,(promote h η hi d).list s hs⟩
  exact (demote h η hi d).list _ (ready.solution SelectionRAM.advances)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
