module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixPositive

@[expose] public section

/-! # Read a marked representative, skipping extensions exactly at depth zero -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {a : α → Deck}

variable (k : α → ℕ) {c : ∀ i, (a i).cache}
    (x : ∀ i, (a i).A.Frame) (w : ∀ i, (a i).G) (j : ∀ i, (a i).I)
    (h : Input Γ a) (old : Loaded Γ a c) (hx : FrameWord Γ a x)
    (fit : ∀ i, (a i).A.length (x i) + k i ≤ (a i).N)
    (hw : MoveWord Γ a w) (hj : Word Γ (fun i => (a i).site (j i)))

include h old hx fit hw hj in
theorem marked (depth : Num Γ k) (candidate : ∀ i, w i ∈ (a i).D.reps (x i) (some (j i))) :
    Word Γ (fun i => Solvable.reply (a i).U
      ((Prefix.arrow (a i).A (a i).D (k i) (c i) (x i) (j i) (w i)).run (a i).F)) := by
  have start := h.basic x hx (fun i => (Nat.le_add_right _ _).trans (fit i))
    (fun i => some (j i)) ((Word.bit _ true).append hj) w hw candidate
  let P := fun i => k i = 0
  apply cases_word (P := P) (bit_isZero depth)
  · apply (start.reindex (@Subtype.val α P)).congr
    intro i
    rw [Prefix.arrow,show k i.val = 0 from i.property,ite_eq_right (Nat.lt_irrefl _)]
    rfl
  let f := @Subtype.val α (fun i => ¬ P i)
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  exact positive (k ∘ f) (fun i => x (f i)) (fun i => w (f i)) (fun i => j (f i))
    (h.pull inc) (Loaded.pull old inc) (Word.reindex hx f) (fun i => fit (f i))
    (Word.reindex hw f) (hj.reindex f) (fun i => Nat.pos_of_ne_zero i.property)
    (start.reindex f)

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
