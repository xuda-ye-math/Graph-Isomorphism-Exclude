module

public import Isomorphism.LogSquared.DisplacementRAM.Comparison

@[expose] public section

/-! # Building the single marked orbit with the prescribed quotient equality -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (Marker select)
open GI.RAM.First.Affine.Chart.Seed (stages)
open GI.Vector.Affine.Job (Seed)

namespace Source
variable (u : Source) (main : GI.CFSG)

abbrev eqB : DecidableEq (u.N.G ⧸ u.w.B) :=
  letI : DecidablePred (· ∈ u.w.B) := fun g =>
    decidable_of_iff (u.N.domain.member u.w.lower.gens g = true)
      ((u.N.domain.member_iff _ _).trans (by rw [u.w.lower.generated]))
  inferInstance

attribute [local instance] eqB

abbrev walk := (u.tag main).reps
abbrev orbit := (u.tag main).roster
abbrev rows := (u.tag main).rows

theorem walk_le : (u.walk main).length ≤
    u.w.points.length * u.d ^ GI.LogSquared.ShortClass.degreePower := by
  have b := (u.tag main).length
  rw [Marker.roster,List.length_map] at b
  exact b

theorem prepared (hs : u.N.action.Simple) (hn : ¬ GI.Vector.Affine.Principal u.N.action u.x.f) :
    (GI.LogSquared.Affine.prepare u.w hs hn main).count = (u.orbit main).points.length := rfl

end Source

attribute [local instance] Source.eqB

namespace Data

variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h

theorem walk : PermList Γ (fun i => ((u i).walk main).map (u i).act) :=
  stages (G := fun i => (u i).N.G) (X := fun i => (u i).N.G ⧸ (u i).w.B)
    (fun i => Marker.moves (u i).w) (fun i => ((u i).tag main).element.val)
    (fun i => (u i).act) (fun i => (u i).N.gens)
    h.seed.degree (h.seed.rows.mul (Sweep.Rank.num_power h.degree GI.LogSquared.ShortClass.degreePower))
    h.seed.perms (fun i => (u i).walk_le main) (h.same main)

theorem count : Num Γ (fun i => ((u i).orbit main).points.length) :=
  OrbitRows.size (fun i => (u i).orbit main) (fun i => (u i).walk main)
    (fun i => ((u i).tag main).element.val) (fun _ => rfl)
    (fun i => (u i).act) (h.walk main)

theorem action (g : ∀ i, (u i).N.G) (hg : Scan.Table Γ (fun i => (u i).act (g i))) :
    Scan.Table Γ (fun i => ((u i).rows main).action.toPerm (g i)) :=
  OrbitRows.table (X := fun i => (u i).N.G ⧸ (u i).w.B)
    (fun i => (u i).orbit main) (fun i => (u i).walk main)
    (fun i => ((u i).tag main).element.val) (fun _ => rfl)
    (fun i => (u i).act) h.seed.degree (h.walk main) (h.same main) g hg

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
