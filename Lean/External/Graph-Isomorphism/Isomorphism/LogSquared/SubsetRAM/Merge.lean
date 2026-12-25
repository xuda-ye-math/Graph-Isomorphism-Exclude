module

public import Isomorphism.LogSquared.SubsetRAM.Bottom

@[expose] public section

/-!
# The mixed outer solver from the actual cover, anchors and child replies

Both tabulations use the already charged full power set. The first computes
all ordered bisections for one mask pair. The second applies the resulting
bottom operator at every translated entry, as in the exact replay identity.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula Image Mixed.Cover GI.RAM.ShortRead GI.Position.Batches
open Mixed.Outer (Axis Data Read Full loop pass replay)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

variable {c r : ∀ i, Matrix (a i)} {I J : ∀ i, Axis (deck (a i))}

theorem Available.translate (start : Available Γ a c)
    (u : Shown Γ (deck ∘ a) I) (v : Shown Γ (deck ∘ a) J) :
    Available Γ a (fun i => subcells (c i) (I i,J i)) := by
  intro β Δ e r he P Q p q
  have left : Shown Δ (deck ∘ (a ∘ e)) (fun i => I (e i)) := u.pull e r he
  have right : Shown Δ (deck ∘ (a ∘ e)) (fun i => J (e i)) := v.pull e r he
  exact (start.pull (Δ := Δ) e r he).get (Shown.union left p) (Shown.union right q)

namespace Input

variable (h : Input Γ a)

include h

theorem pulseResult (start : Available Γ a c) :
    Available Γ a (fun i => pulse (a i) (c i)) := by
  intro β Δ e r he I J u v
  have k := h.pull (Δ := Δ) e r he
  have source := start.pull (Δ := Δ) e r he
  exact k.bottomResult (source.translate (I := I) (J := J) u v)

theorem roundCount : Num Γ (fun i => rounds (a i)) := by
  apply (Cap.capped h.power (Cap.log_num h.count)).congr
  intro i
  rw [rounds,GI.Position.Equalizer.Ordered.length]
  exact min_eq_right (Nat.pow_le_pow_right (by decide) (Cap.log_le _))

theorem final (start : Available Γ a c) :
    Available Γ a (fun i => (pulse (a i))^[rounds (a i)] (c i)) := by
  refine h.iterate (fun i j => (pulse (a i))^[j] (c i)) h.roundCount
    start (fun i => pulse_size (a i) (c i)) ?_
  intro β Δ e r he t old
  simp only [Function.iterate_succ_apply']
  exact (h.pull (Δ := Δ) e r he).pulseResult old

theorem evaluate (start : Available Γ a c) :
    Returned Γ a (fun i => (solve (ρ (a i)) (deck (a i)).d (a i).gens (c i)).run
      (a i).intersection) := by
  have done := h.final start
  have empty := Outer.Mask.empty (A := deck ∘ a) h.count
  exact Returned.congr (done.get empty empty) (fun i =>
    (replay (ρ (a i)) (deck (a i)).d (a i).gens (a i).intersection _ (c i)).symm)

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay
