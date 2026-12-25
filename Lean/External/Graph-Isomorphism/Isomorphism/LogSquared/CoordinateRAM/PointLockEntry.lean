module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockDecode

@[expose] public section

/-! # Convert a frame rank into an actual position number and a local rank -/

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

open BranchPlan.Reached
variable [∀ i, Fintype (x i).I]

theorem Names.ranked (h : Names Γ x) (k : ∀ i, Heavy (x i).A (x i).w (x i).u)
    (hk : Num Γ (fun i => Roster.rank (Hit.sites (x i)) (k i))) :
    Num Γ (fun i => ((x i).numberAt (k i).val).val) := by
  have r : Num Γ (fun i => ((x i).numberAt
      ((Hit.sites (x i)).rows.get (Roster.position (Hit.sites (x i)) (k i))).val).val) :=
    h.heavyList.get (fun i => Roster.position (Hit.sites (x i)) (k i)) hk
  exact r.congr fun _ => by rw [Roster.retrieve]

variable (a : PointBoard)
abbrev vecAt := alphabet a.D (Main a.D).subtype (main_names a.D)
abbrev formAt := dualAlphabet a.D (Main a.D).subtype (main_names a.D)

theorem Names.vectorEntry (h : Names Γ x) (s : Sizes Γ x)
    (v : ∀ i, (globalHeavy (x i).D).Vectors)
    (hv : Num Γ (fun i => Roster.rank (x i).vectorList (v i))) :
    Num Γ (fun i => ((x i).numberAt (v i).1.val).val) ∧
    Num Γ (fun i => Roster.rank ((x i).vecAt (v i).1) (v i).2) := by
  obtain ⟨p,q⟩ := Roster.decode (fun i => Hit.sites (x i)) (fun i => (x i).vecAt)
    (fun i => (x i).vectorList) (fun _ => rfl) h.heavyList.count s v hv
  exact ⟨h.ranked _ p,q⟩

theorem Names.formEntry (h : Names Γ x) (s : Sizes Γ x)
    (v : ∀ i, (globalHeavy (x i).D).Forms)
    (hv : Num Γ (fun i => Roster.rank (x i).formList (v i))) :
    Num Γ (fun i => ((x i).numberAt (v i).1.val).val) ∧
    Num Γ (fun i => Roster.rank ((x i).formAt (v i).1) (v i).2) := by
  have w : Num (Γ.bindFin fun i => (heavyOrder (x i).D).length)
      (fun z => ((x z.1).formAt ((heavyOrder (x z.1).D).get z.2)).rows.length) :=
    Num.congr s fun _ => (List.length_map _).symm
  obtain ⟨p,q⟩ := Roster.decode (fun i => Hit.sites (x i)) (fun i => (x i).formAt)
    (fun i => (x i).formList) (fun _ => rfl) h.heavyList.count w v hv
  exact ⟨h.ranked _ p,q⟩

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
