module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixMarked

@[expose] public section

/-! # Filter marked representatives by the left difference and merge their replies -/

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

include h hx hw hj in
theorem choices (bound : Fit a x) :
    Archive.Visible Γ (fun i => (a i).image)
      (fun i => Prefix.choices (a i).A (a i).D (x i) (w i) (j i)) := by
  let l := fun i => (a i).D.reps (x i) (some (j i))
  let m := fun i => (l i).length
  have row := h.here.reps x hx bound (fun i => some (j i)) ((Word.bit _ true).append hj)
  exact row.filter (fun i y => (a i).D.member (x i) ((w i)⁻¹ * y))
    ((h.pull (extendBy Γ m)).difference (x := fun z => x z.1) (Word.liftFin hx m)
      (fun z => bound z.1) (v := fun z => w z.1) (w := fun z => (l z.1).get z.2)
      (Word.liftFin hw m) row.entries)

set_option maxHeartbeats 650000 in
include h old hx fit hw hj in
theorem atSite (depth : Num Γ k) :
    Word Γ (fun i => Solvable.reply (a i).U
      ((Prefix.localPlan (a i).A (a i).D (k i) (c i) (x i) (w i) (j i)).run (a i).F)) := by
  let l := fun i => Prefix.choices (a i).A (a i).D (x i) (w i) (j i)
  let m := fun i => (l i).length
  have row := choices x w j h hx hw hj (fun i => (Nat.le_add_right _ _).trans (fit i))
  have e := extendBy Γ m
  refine locals (U := fun i => (a i).U) (F := fun i => (a i).F) (A := fun i => (a i).A) (fun i => (a i).D) k c x w j h.service row.count ?_
  exact marked (a := fun z : Σ i, Fin (m i) => a z.1) (c := fun z => c z.1) (fun z => k z.1) (fun z => x z.1) (fun z => (l z.1).get z.2)
    (fun z => j z.1) (h.pull e) (Loaded.pull old e) (Word.liftFin hx m)
    (fun z => fit z.1) row.entries (hj.liftFin m) (depth.liftFin m)
    (fun z => (List.mem_filter.mp ((l z.1).get_mem z.2)).1)

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
