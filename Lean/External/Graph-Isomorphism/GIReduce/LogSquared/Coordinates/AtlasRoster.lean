module

public import GIReduce.LogSquared.Coordinates.AtlasReturn
public import GIReduce.Algebra.Finite.Affine.Add

@[expose] public section

/-!
# Mixed presentation on the full lifted subgroup with an explicit ambient roster
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches
open GI.Vector.Affine.Frame.Coordinate.Chart.Action
variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {r : ℕ} (h : LinearLayout A w u r p) (s : List A.ambient)

instance baseFinite : Finite D.Base := by
  let _ := D.finite
  infer_instance

instance baseEq : DecidableEq D.Base := inferInstanceAs (DecidableEq (∀ i, (D.chart i).G))

omit [DecidableEq X] [DecidableEq G] [Fintype ι] in
include h in
theorem occupancy (x : X) :
    Nat.card (D.lifted.locals (D.lifted.color x)) ≤ 2^(r^2) :=
  (D.size (A.color x)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (h.bounded x) _))

def roster : RosterData D.lifted (r^2) :=
  RosterData.build D.lifted _ D.positionOrder.positions
    D.positionOrder.complete D.positionOrder.distinct
    (fun x => D.atColor (A.color x)) (fun _ => D.color_full _) (D.occupancy h)

omit [DecidableEq G] in
theorem roster_length :
    (D.roster h).ambient.length ≤
      Fintype.card X * (2^(r^2) + (Fintype.card X^3 + Fintype.card X^2)) :=
  RosterData.ambient_length D.lifted _ _ _ _ _ _ (D.occupancy h)

abbrev subgroup := listGroup (D.raised s)

def presentation : Presentation D.lifted (D.subgroup s).subtype D.lifted.Point (r^2) where
  domain := D.lifted.domain (D.roster h).positions (D.roster h).localList
    (D.roster h).complete (D.roster h).full
  positions := (D.roster h).positions
  complete := (D.roster h).complete
  distinct := (D.roster h).distinct
  ambient := (D.roster h).ambient
  ambient_top := (D.roster h).ambient_top
  actual := asMembers _ (D.raised s) rfl
  actual_top := asMembers_generated _ _ _
  injective := (D.subgroup s).subtype_injective
  sizes := D.occupancy h

theorem actual_length :
    (D.presentation h s).actual.length ≤ s.length + u * 2^(r^2) := by
  change (asMembers (D.subgroup s) (D.raised s) rfl).length ≤ _
  rw [asMembers,List.length_map,List.length_attach]
  exact D.raised_length h s

end Atlas
end
end GI.LogSquared.Coordinates
