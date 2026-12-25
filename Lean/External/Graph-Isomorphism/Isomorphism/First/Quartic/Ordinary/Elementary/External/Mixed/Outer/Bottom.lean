module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Stage
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Bounds

@[expose] public section

/-!
# Computing the complete point table and intersecting with the empty cell
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

namespace Input

variable (h : Input Γ a) {c : ∀ i, Matrix (a i)}

include h

theorem iterate (g : ∀ i, ℕ → Matrix (a i)) {m : α → ℕ} (nm : Num Γ m)
    (init : Available Γ a (fun i => g i 0))
    (cap : ∀ i k I J, (fields (a i) (g i (k+1)) I J).length ≤ limit (a i))
    (next : ∀ {γ : Type} {Θ : Context γ} (e : γ → α) (r : Γ.Key → Θ.Key),
      (∀ j i, Θ.val (r j) i = Γ.val j (e i)) → ∀ t : γ → ℕ,
      Available Θ (a ∘ e) (fun i => g (e i) (t i)) →
      Available Θ (a ∘ e) (fun i => g (e i) (t i+1))) :
    Available Γ a (fun i => g i (m i)) :=
  loop h.full (fun i j => fields (a i) (g i j)) nm h.limit_num init cap next

variable (start : Available Γ a c)

include start

theorem bisected : Available Γ a (fun i => stage (a i) (c i) ((board (a i)).n+1)) := by
  have init : Available Γ a (fun i => stage (a i) (c i) 0) := by
    intro β Δ e r he I J u v
    exact Word.bit Δ false
  refine h.iterate (fun i => stage (a i) (c i)) (h.masks.count.add (Num.const _ 1))
    init (fun i => stage_size (a i) (c i)) ?_
  intro β Δ e r he t old
  exact (h.pull (Δ := Δ) e r he).step (k := t) (start.pull e r he) old

theorem bottomResult :
    Returned Γ a (fun i => (one (ρ (a i)) (board (a i)).d (a i).N.R.actual (c i)).run
      (a i).N.intersection) := by
  have zero := Mask.empty (A := board ∘ a) h.masks.count
  have all := Mask.univ (A := board ∘ a) h.masks.count
  have first := start.get zero zero
  have last := (h.bisected start).get all all
  exact Returned.congr (h.intersect first last) (fun i => (bottom (a i) (c i)).symm)

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
