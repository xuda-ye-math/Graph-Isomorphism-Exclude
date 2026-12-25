module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixOne

@[expose] public section

/-! # Assemble the full solver from its finite fields and the supplied intersection program -/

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

namespace Input
variable (h : Input Γ a)
include h

theorem atAddress (k : α → ℕ) (hk : Num Γ k) {c : ∀ i, (a i).cache} (data : Loaded Γ a c)
    (r : ∀ i, Fin (a i).tape.length) (hr : Num Γ (fun i => (r i).val))
    (within : ∀ i, (a i).A.length ((a i).tape.get (r i)).1 + k i ≤ (a i).N) :
    Word Γ (fun i => let p := (a i).tape.get (r i)
                     Solvable.reply (a i).U
                       ((Prefix.cell (a i).A (a i).D (k i) (c i) p.1 p.2).run (a i).F)) := by
  let t := fun i => (a i).tape.get (r i)
  have x : FrameWord Γ a (fun i => (t i).1) := h.frameList.get r hr
  have w : MoveWord Γ a (fun i => (t i).2) := h.moveList.get r hr
  exact oneCell k (fun i => (t i).1) (fun i => (t i).2) h data x within w hk
    (fun i => ((a i).tape_mem (t i).1 (t i).2 (List.get_mem _ _)).2)

theorem activeCells :
    Cells (fun i => (a i).D) (fun i => (a i).N) Γ (fun i => (a i).U) (fun i => (a i).F) := by
  intro β Δ e inc k depth _ old δ Θ g j r hr within
  let c := fun i => previous (a (e i)).A (a (e i)).D (a (e i)).N (a (e i)).F (k i)
  have data : Loaded Δ (a ∘ e) c := old
  have s := (h.pull inc).pull j
  exact s.atAddress (fun i => k (g i)) (depth.weaken j) (Loaded.pull data j) r hr within

theorem result :
    Word Γ (fun i => Solvable.reply (a i).U
      ((Prefix.solve (a i).A (a i).D (a i).N).run (a i).F)) :=
  solver (A := fun i => (a i).A) (fun i => (a i).D) (fun i => (a i).N)
    h.service h.ready h.activeCells

end Input

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
