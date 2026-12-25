module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Bottom
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Padded

@[expose] public section

/-!
# The mixed outer solver from the actual cover, anchors and child replies

Both tabulations use the already charged full power set. The first computes
all ordered bisections for one mask pair. The second applies the resulting
bottom operator at every translated entry, as in the exact replay identity.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

variable {c r : ∀ i, Matrix (a i)} {I J : ∀ i, Axis (board (a i))}

theorem Available.translate (start : Available Γ a c)
    (u : Shown Γ (board ∘ a) I) (v : Shown Γ (board ∘ a) J) :
    Available Γ a (fun i => subcells (c i) (I i,J i)) := by
  intro β Δ e r he P Q p q
  have left : Shown Δ (board ∘ (a ∘ e)) (fun i => I (e i)) := u.pull e r he
  have right : Shown Δ (board ∘ (a ∘ e)) (fun i => J (e i)) := v.pull e r he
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
  apply (Cap.capped h.masks.power (Cap.log_num h.masks.count)).congr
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

theorem merge : Local.Merge Γ a := by
  intro read
  have done := h.final (h.padded read)
  have empty := Mask.empty (A := board ∘ a) h.masks.count
  exact Returned.congr (done.get empty empty) (fun i => (precise (a i)).symm)

end Input

theorem merge (h : Mixed.Cover.Input Γ a)
    (v : EqualizerRAM.Exposed Γ (fun i => (a i).N.R) (fun i => (a i).S.v)) :
    Local.Merge Γ a :=
  Input.merge ⟨h,v⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
