module

public import Isomorphism.SingleExponential.Affine.Seed.Matrix

@[expose] public section

/-!
# Selecting the chart before the local matrix computation
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.SingleExponential

variable {α : Type} {Γ : Context α} {d : α → ℕ}

theorem singleExponentialCutoff (b : ℕ) (hd : Num Γ d) (h : ∀ a, 5 ≤ d a)
    (hw : Num Γ (fun a => workScale (d a))) :
    Num Γ (fun a => Job.Seed.cap (d a) b) := by
  have hp : Num Γ (fun a => (Scales.mk (d a)).P) := by
    apply (Cap.capped (Cap.fixed_power hw 64) (Cap.square hd)).congr
    intro a
    exact min_eq_right (request_le_work_pow (by have := h a; omega : 2 ≤ d a))
  exact Cap.fixed_power hp (max 33 b)

namespace Input

variable {p m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) {b : ℕ} (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)

include h

theorem singleExponentialPrepare (aux : Solver) (ha : Physical aux) (hx : Data Γ u x) (hd : Num Γ d) (hD : ∀ a, 5 ≤ d a)
    (hw : Num Γ (fun a => workScale (d a))) :
    Word Γ (fun a => packet (w a) (localService (w a) (aut a) (hs a) (ho a) aux) (u a)) := by
  let pred := fun a => (w a).order (Origin (w a)) ≤ Job.Seed.cap (d a) b
  have hb := singleExponentialCutoff b hd hD hw
  apply cases_word (P := pred) (h.order_test (fun a => Origin (w a)) h.factorGens hb)
  · let e := @Subtype.val α pred
    have t := h.reindex e
    have hc := t.regular (fun z => aut (e z)) (fun z => hs (e z)) (fun z => ho (e z))
      (hb.reindex e) (fun z => z.property)
    exact t.singleExponentialPacketWord (hx.reindex e) (fun z => aut (e z)) (fun z => hs (e z))
      (fun z => ho (e z)) aux ha (hw.reindex e) (hb.reindex e)
      (.inl fun z => z.property) (by simp only [chart_eq]; exact hc)
  · let e := @Subtype.val α (fun a => ¬pred a)
    have t := h.reindex e
    have hc := t.natural (fun z => aut (e z)) (fun z => hs (e z)) (fun z => ho (e z))
      (hd.reindex e) (fun z => z.property)
    exact t.singleExponentialPacketWord (hx.reindex e) (fun z => aut (e z)) (fun z => hs (e z))
      (fun z => ho (e z)) aux ha (hw.reindex e) (hb.reindex e)
      (.inr fun z => z.property) (by simp only [chart_eq]; exact hc)

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
