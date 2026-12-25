module

public import Isomorphism.LogSquared.FrameRAM.MovesShrink
public import Isomorphism.LogSquared.FrameRAM.MovesInherited
public import Isomorphism.LogSquared.FrameRAM.PlanePush

@[expose] public section

/-! # Keep the final nonzero space when the selector reports simplicity -/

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
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable {u : ∀ i, (a i).Space} (h : Display Γ u)
include h

theorem Display.shrink : Display Γ (a := a) (fun i => (u i).shrink) := by
  refine ⟨h.toRead,?_⟩
  have s := h.inside.cut
  let P := fun i => (u i).inside.cut.length = 0
  apply cases_word (bit_isZero (Elimination.count s))
  · let e := @Subtype.val α P
    exact (h.rows.reindex e).congr (fun i => by
      rw [Space.shrink,dite_eq_left (List.length_eq_zero_iff.mp i.property)];rfl)
  let e := @Subtype.val α (fun i => ¬ P i)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have ne : ∀ i, (u (e i)).inside.cut ≠ [] :=
    fun i e' => i.property (List.length_eq_zero_iff.mpr e')
  have t : Display (Γ.reindex e) (a := fun i => a (e i))
      (fun i => (u (e i)).smaller (ne i)) :=
    ⟨h.toRead.pull inc,(h.pull inc).includeMap.pushRows _ (s.reindex e)⟩
  exact t.pack.rows.congr (fun i => by rw [Space.shrink,dite_eq_right (ne i)])
end Moves

end Node

end GI.LogSquared.FrameRAM
end
