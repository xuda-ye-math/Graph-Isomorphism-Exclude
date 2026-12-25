module

public import Isomorphism.LogSquared.CoordinateRAM.PointBranchInputs

@[expose] public section

/-! # A faithful reply from the reached table entries and successful corrections -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.RAM.ShortRead
open GI.LogSquared.Positions.Mixed (limit level)
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

namespace BranchPlan
variable {r : α → ℕ} [∀ i, Fintype (x i).I] (d : ∀ i, (x i).BranchPlan (r i))

variable (h : Names Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i)
    (p : Num Γ (fun i => limit (r i) (level (x i).u)))
    (c : ReadsCells d Γ) (f : ReadsCorrection d Γ)
include h B p c f

theorem branches :
    BranchReader Γ x (fun i => (d i).layout.slots) (fun i => (d i).answers) := by
  intro β Δ e inc t ht g s
  obtain ⟨m,hm,hb⟩ := B
  have k := h.pull inc
  have z := k.relax ⟨_,hm.weaken inc,fun i => hb (e i)⟩
    (fun i => (d (e i)).layout) s (p.weaken inc) (fun i => (d (e i)).table)
    t (c inc t ht g s)
  refine correctVisible (fun i => d (e i)) k ?_ t ht g s z
  intro γ Θ v j
  exact f (e := e ∘ v) (Δ := Θ)
    ⟨j.port ∘ inc.port,fun y i => (j.value (inc.port y) i).trans (inc.value y (v i))⟩

theorem render {m : α → ℕ} (hm : Num Γ m) (cap : ∀ i, (x i).costNames ≤ m i)
    (s : PermList Γ (fun i => ((x i).D.raised (x i).s).map (x i).fullAction)) :
    Word Γ (fun i => Solvable.reply (x i).faithfulAction (d i).result) :=
  h.round (fun i => (d i).layout.slots) hm cap s (fun i => (d i).answers)
    (branches d h B p c f)

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
