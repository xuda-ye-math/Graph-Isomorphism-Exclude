module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanLeaf

@[expose] public section

/-! # Read the actual tail and its shifted subspace request -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

variable {u : ∀ i, Stored (d i)} (w : ∀ i, ProductWork (u i))

theorem Visible.spanShift (h : Lengths Γ x) (v : Visible l Γ) :
    Scan.Table Γ (fun i => (x i).fullAction (l i).spanMove) := by
  have q := (Pullback.parts (fun i => (x i).stabilizerAction) (fun i => (l i).q)
    h.total v.branch).2
  apply Word.congr (q.mul v.move h.total)
  intro i
  dsimp only [Reached.spanMove]
  rw [map_mul]
  rfl

theorem Visible.offset (h : Lengths Γ x) (v : Visible l Γ)
    (g : ∀ i, (l i).Batch) (hg : Scan.Table Γ (fun i => (l i).batchAct (g i))) :
    Scan.Table Γ (fun i => (x i).fullAction ((g i).val * (l i).spanMove)) := by
  apply Word.congr (hg.mul (v.spanShift h) h.total)
  intro i
  exact congrArg (Codec.permutation _).put
    (map_mul (x i).fullAction (g i).val (l i).spanMove).symm

def Leaves (l : ∀ i, Reached (d i)) (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (l (e i)).Batch, (∀ i, g i ∈ (l (e i)).coreTails) →
      Scan.Table Δ (fun i => (l (e i)).batchAct (g i)) →
      Scan.Table Δ (fun i => (x (e i)).fullAction ((g i).val * (l (e i)).spanMove)) →
      Word Δ (fun i => Solvable.reply (l (e i)).productAct
        ((l (e i)).productAt (u (e i)) (w (e i)).solver (g i)).answer)

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
