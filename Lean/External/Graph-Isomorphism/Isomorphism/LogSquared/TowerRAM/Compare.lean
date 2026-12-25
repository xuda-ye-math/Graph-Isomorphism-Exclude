module

public import Isomorphism.LogSquared.TowerRAM.Panel

@[expose] public section

/-! # Rendering and running the head comparison from the restored grid -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.Large.Linear
open GI.LogSquared.Affine (Marker)
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect (Source Fields)

namespace Reading
variable {p : α → Sweep.Port} {u : α → ShortPerfect.Source} (k : Reading Γ p u)
include k

theorem compare (v : ∀ i, (u i).Grid) (M : Word Γ (fun i => (u i).packed (v i)))
    (hv : ∀ i, (u i).valid (v i)) {s : α → Script}
    {y : ∀ i, GI.Tables.Answer (u i).top.range}
    (ok : ∀ i, Panel.Compared (p i) (u i) (v i) (k.eq i) (hv i) (s i) (y i)) :
    Plays Γ s (fun i => Solvable.reply (u i).projected.action (y i)) := by
  let T := fun i => Panel.top (p i) (u i) (k.eq i)
  let S := fun i => Panel.split (p i) (u i) (k.eq i)
  have h := LinearPlay.headGiven T (fun i => Early.letters (p i).F)
    k.fields.basic.degree k.fields.top_gens
  choose b m eq using ok
  have run := k.supply.tables id ⟨id,fun _ _ => rfl⟩ T S
    (fun i => (u i).checked (v i) (hv i)) b m h (k.fields.checked_packet v M hv)
  exact run.congr (fun i => (eq i).1.symm)
    (fun i => congrArg (Solvable.reply (u i).projected.action) (eq i).2.symm)

end Reading

end GI.LogSquared.Wide.Wire.TowerPlay
end
