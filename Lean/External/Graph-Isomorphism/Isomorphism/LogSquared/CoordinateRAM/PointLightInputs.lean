module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightBoard

@[expose] public section

/-! # Reduce the light service on an issued ticket to native linear algebra -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

structure LinearInputs {t : α → ℕ} (Γ : Formula.Context α) (x : ∀ i, LightRAM.Root (t i)) : Prop where
  field : Nonunit.Visible Γ (fun i => (x i).e)
  n : Num Γ (fun i => (x i).N.n)
  m : Num Γ (fun i => (x i).N.m)
  source : Word Γ (fun i => (x i).row (x i).N.x)
  target : Word Γ (fun i => (x i).row (x i).N.y)
  columns : Word ((Γ.bindFin fun i => (x i).N.m).bindFin fun z => (x z.1).N.n)
    (fun z => (x z.1.1).row ((x z.1.1).coefficient z.1.2 z.2))
  act : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (x (e i)).N.A.ambient) (v : ∀ i, (x (e i)).N.V),
      Scan.Table Δ (fun i => (x (e i)).tail (g i)) →
      Word Δ (fun i => (x (e i)).row (v i)) →
      Word Δ (fun i => (x (e i)).row ((x (e i)).N.D.action.act (g i) (v i)))

namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

theorem inputs (h : LightBoard Γ (fun i => (q i).a))
    (v : BranchPlan.Visible (fun i => (q i).l) Γ)
    (b : LinearInputs Γ (fun i => (q i).root)) :
    LightRAM.Root.Data Γ (fun i => (q i).root) := by
  have r := scanned (q := q) h v
  have k := slots (q := q) r.toDisplay h.colors
  have t := h.moves (fun i => (q i).d)
  exact ⟨h.budget.time,h.budget.scale,b.field,b.n,b.m,k.count,h.names.toLengths.total,
    actual (q := q) r h.colors,ambient (q := q) r h.colors h.tests t,
    marks (q := q) k h.tests,sizes (q := q) k h.names.toLengths,
    flags (q := q) k h.colors,fibers (q := q) k h.same,
    b.source,b.target,b.columns,b.act,reserve (q := q) h.budget⟩

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
