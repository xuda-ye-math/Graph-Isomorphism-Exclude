module

public import Isomorphism.LogSquared.CoordinateRAM.PointBranchPlan

@[expose] public section

/-! # Expose exactly the table entries and successful corrections reached by a round -/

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

def ReadsCells (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ i, (x (e i)).upper, (∀ i, t i ∈ (x (e i)).representatives) →
    Scan.Table Δ (fun i => (x (e i)).faithfulAction (t i)) →
    PermList Δ (fun i => ((x (e i)).initialList (d (e i)).layout.slots).map
      (x (e i)).stabilizerAction) →
    CellReader Δ (fun i => x (e i)) (fun i => r (e i)) (fun i => (d (e i)).table (t i))

def ReadsCorrection (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ i, (x (e i)).upper, (∀ i, t i ∈ (x (e i)).representatives) →
    Scan.Table Δ (fun i => (x (e i)).faithfulAction (t i)) →
    PermList Δ (fun i => ((x (e i)).initialList (d (e i)).layout.slots).map
      (x (e i)).stabilizerAction) →
    ∀ z : ∀ i, GeneratorCoset (x (e i)).fixedGroup,
      (∀ i, (d (e i)).trial (t i) = some (z i)) →
      Word Δ (fun i => Pullback.coset (x (e i)).stabilizerAction (z i)) →
      Word Δ (fun i => Solvable.reply (x (e i)).stabilizerAction
        ((d (e i)).correction (t i) (z i)))

theorem correctVisible (h : Names Γ x) (f : ReadsCorrection d Γ)
    (t : ∀ i, (x i).upper) (ht : ∀ i, t i ∈ (x i).representatives)
    (g : Scan.Table Γ (fun i => (x i).faithfulAction (t i)))
    (s : PermList Γ (fun i => ((x i).initialList (d i).layout.slots).map (x i).stabilizerAction))
    (w : Word Γ (fun i => Solvable.reply (x i).stabilizerAction ((d i).trial (t i)))) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction ((d i).answers (t i))) := by
  let y := fun i => (d i).trial (t i)
  let u := fun i => (x i).stabilizerAction
  let P := fun i => y i = none
  apply cases_word (P := P) (Solvable.absent u y w)
  · apply (Word.bit _ false).congr
    intro i
    simp only [answers,show (d i.val).trial (t i.val) = none from i.property,Option.bind]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  choose z hz using fun i : {i // ¬P i} => Option.ne_none_iff_exists'.mp i.property
  have a := Pullback.content u y h.total w
  have q : Word (Γ.reindex e) (fun i => Pullback.coset (u (e i)) (z i)) := by
    apply (a.reindex e).congr
    intro i
    exact congrArg (Pullback.coset (u (e i))) (by rw [hz i]; rfl)
  apply (f inc (fun i => t (e i)) (fun i => ht (e i)) (g.reindex e)
    (s.reindex e) z hz q).congr
  intro i
  exact congrArg (Solvable.reply (u (e i))) (by
    change _ = (y (e i)).bind _
    rw [hz i]
    rfl)

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
