module

public import Isomorphism.SingleExponential.Subset.Stage
public import Isomorphism.SingleExponential.Subset.Bounds

@[expose] public section

/-!
# Computing the complete point table and intersecting with the empty cell
-/

noncomputable section

namespace GI.RAM.SingleExponential.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula First First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
open GI.RAM.ShortRead GI.Position.Batches

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Mode}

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

theorem bisected : Available Γ a (fun i => stage (a i) (c i) ((chart (a i)).n+1)) := by
  have init : Available Γ a (fun i => stage (a i) (c i) 0) := by
    intro β Δ e r he I J u v
    exact Word.bit Δ false
  refine h.iterate (fun i => stage (a i) (c i)) (h.count.add (Num.const _ 1))
    init (fun i => stage_size (a i) (c i)) ?_
  intro β Δ e r he t old
  exact (h.pull (Δ := Δ) e r he).step (k := t) (start.pull e r he) old

theorem bottomResult :
    Returned Γ a (fun i => (one (ρ (a i)) (chart (a i)).d (a i).gens (c i)).run
      (a i).solve) := by
  have zero := Mask.empty (A := chart ∘ a) h.count
  have all := Mask.univ (A := chart ∘ a) h.count
  have first := start.get zero zero
  have last := (h.bisected start).get all all
  exact Returned.congr (h.intersect first last) (fun i => (bottom (a i) (c i)).symm)

end Input

end GI.RAM.SingleExponential.Subset
