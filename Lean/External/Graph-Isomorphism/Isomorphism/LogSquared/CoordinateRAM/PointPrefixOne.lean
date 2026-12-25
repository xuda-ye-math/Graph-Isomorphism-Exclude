module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixChoice

@[expose] public section

/-! # Calculate an active cell from the unmarked slot and its marked comparisons -/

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

set_option maxHeartbeats 650000 in
include h old hx fit hw in
theorem oneCell (depth : Num Γ k) (hw' : ∀ i, w i ∈ (a i).D.reps (x i) none) :
    Word Γ (fun i => Solvable.reply (a i).U
      ((Prefix.cell (a i).A (a i).D (k i) (c i) (x i) (w i)).run (a i).F)) := by
  let m := fun i => (a i).D.indices.length
  have e := extendBy Γ m
  have start := h.basic x hx (fun i => (Nat.le_add_right _ _).trans (fit i))
    (fun _ => none) (Word.const _ []) w hw hw'
  refine cell (A := fun i => (a i).A) (fun i => (a i).D) k c x w h.service start
    h.indices.count ?_
  exact atSite (a := fun z : Σ i, Fin (m i) => a z.1) (c := fun z => c z.1)
    (fun z => k z.1) (fun z => x z.1) (fun z => w z.1)
    (fun z => (a z.1).D.indices.get z.2) (h.pull e) (Loaded.pull old e)
    (Word.liftFin hx m) (fun z => fit z.1) (Word.liftFin hw m)
    h.indices.entries (depth.liftFin m)

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
