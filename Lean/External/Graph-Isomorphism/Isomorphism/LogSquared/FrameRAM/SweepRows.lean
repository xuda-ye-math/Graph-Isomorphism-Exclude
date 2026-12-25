module

public import Isomorphism.LogSquared.FrameRAM.SweepPack

@[expose] public section

/-! # Supply the full sweep from individual readable rows in current subgroups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open Support
variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {k : α → ℕ} (span : SpanRead Γ a l k) (f : ∀ i j (c : GeneratorCoset (a i).H),
      ((a i).current c).Filtered ((a i).batch (l i) (k i) j))

include span in
theorem Entry.rowSweep (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (op : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (words (l (e i)).length (k (e i))).length, Num Δ (fun i => (j i).val) →
      ∀ c : ∀ i, GeneratorCoset (a (e i)).H,
      let b := fun i => (a (e i)).current (c i)
      let u := fun i => l (e i)
      Entry Δ b u → PointsRead Δ b (fun i => ys (e i)) →
      Mask Δ b u (fun i => (b i).batch (u i) (k (e i)) (j i)) →
      Word Δ (fun i => (b i).output (f (e i) (j i) (c i)).answer)) :
    Word Γ (fun i => (a i).output (swept (fun j =>
      (a i).screen ((a i).batch (l i) (k i) j) (f i j)))) := by
  apply h.sweepWord span
  intro β Δ e inc j hj _ r hr _
  apply (h.pull inc).readScreen (fun i => (a (e i)).batch (l (e i)) (k (e i)) (j i))
    (fun i => f (e i) (j i)) r (p.pull inc) hr
  intro c _ _ d q
  let g := @Subtype.val β (fun i => r i ≠ none)
  have step : Inclusion Γ (Δ.reindex g) (e ∘ g) :=
    ⟨inc.port,fun t i => inc.value t (g i)⟩
  exact op step (fun i => j (g i)) (hj.reindex g) c d q
    (d.batchMask (span.transport step (fun _ => rfl) (fun _ => rfl)) (fun i => j (g i)) (hj.reindex g))

end Node

end GI.LogSquared.FrameRAM
end
