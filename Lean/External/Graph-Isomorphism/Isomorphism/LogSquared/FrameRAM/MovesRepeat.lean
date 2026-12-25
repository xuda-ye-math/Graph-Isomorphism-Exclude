module

public import Isomorphism.LogSquared.FrameRAM.MovesInherited
public import Isomorphism.LogSquared.FrameRAM.MovesBounds

@[expose] public section

/-! # Polynomial iteration with bounded ambient-space records -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable (h : Read Γ a)
include h

theorem Read.repeat (D : ∀ i, ℕ → (a i).Space) (start : Display Γ (a := a) (fun i => D i 0))
    (limit : ∀ i k, (D i k).rows.length ≤ (a i).n)
    (step : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : β → ℕ, Display Δ (a := fun i => a (e i)) (fun i => D (e i) (j i)) →
        Display Δ (a := fun i => a (e i)) (fun i => D (e i) (j i + 1)))
    {n : α → ℕ} (hn : Num Γ n) : Display Γ (a := a) (fun i => D i (n i)) := by
  let v := fun i k => BasisRAM.matrix (a i).b (D i k).rows
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have key : Display Δ (a := fun z => a z.1) (fun z => D z.1 z.2) :=
    ⟨h.pull inc,Word.input Δ none⟩
  exact ⟨h,Word.iterate (v := v) start.rows hn (step inc Prod.snd key).rows
    (Elimination.capacity_num h.base.prime h.base.size h.base.width)
    (fun i k _ => (D i k).room (limit i k))⟩
end Moves

end Node

end GI.LogSquared.FrameRAM
end
