module

public import GIMachine.Quartic.Affine.Seed.Matrix
public import GIMachine.Quartic.Affine.Nonprincipal.Embedding
public import GIMachine.First.Cap.Log
public import Isomorphism.Quartic.Affine.Recognize.Result

@[expose] public section

/-!
# Selecting the chart before the local matrix computation

The same cutoff as in the affine service determines the representation.
The small branch enumerates the lifted simple factor. On overflow the
recognition algorithm supplies a natural permutation representation.
Both presentations use the same row transporters.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.Quartic

variable {α : Type} {Γ : Context α} {d : α → ℕ}

theorem cutoff (b : ℕ) (hd : Num Γ d) (h : ∀ a, 5 ≤ d a)
    (hw : Num Γ (fun a => workScale (d a))) :
    Num Γ (fun a => Job.Seed.cap (d a) b) := by
  have hp : Num Γ (fun a => (Scales.mk (d a)).P) := by
    apply (Cap.capped hw (Cap.square hd)).congr
    intro a
    exact min_eq_right ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_left (Nat.clog_le_of_le_pow (degree_pow (h a))) 2)).trans
        (request_le_work _))
  exact Cap.fixed_power hp (max 33 b)

namespace Input

variable {p m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) {b : ℕ} (aut : ∀ a, GI.Simple.ExceptionalAut.{0} (d a) b)
    (hs : ∀ a, (M a).action.Simple) (ho : ∀ a, ¬ Principal (M a).action (x a).f)

include h

theorem regular (hb : Num Γ (fun a => Job.Seed.cap (d a) b))
    (ht : ∀ a, (w a).order (Origin (w a)) ≤ Job.Seed.cap (d a) b) :
    Presented Γ u x w (fun a => (service (w a) (aut a) (hs a) (ho a)).chart) := by
  have he : (fun a => (service (w a) (aut a) (hs a) (ho a)).chart) =
      (fun a => (w a).regularChart (Origin (w a)) (hs a) (ho a)) := by
    funext a
    simp only [service,Job.Seed.directService,dite_eq_left (ht a)]
  rw [he]
  have hn := h.order (fun a => Origin (w a)) h.factorGens hb ht
  refine ⟨hn,?_⟩
  intro β Δ e r hr g hg
  have t := h.pull (Δ := Δ) e r hr
  exact t.smallEmbedding (fun z => Origin (w (e z))) t.factorGens (hn.pull e r hr) g hg

theorem natural (hd : Num Γ d)
    (ht : ∀ a, ¬ (w a).order (Origin (w a)) ≤ Job.Seed.cap (d a) b) :
    Presented Γ u x w (fun a => (service (w a) (aut a) (hs a) (ho a)).chart) := by
  let hc := fun a => (w a).large_order (Origin (w a)) (aut a) (Nat.lt_of_not_ge (ht a))
  have he : (fun a => (service (w a) (aut a) (hs a) (ho a)).chart) =
      (fun a => ((w a).recognize (Origin (w a)) (hc a)).chart (hs a) (ho a)) := by
    funext a
    simp only [service,Job.Seed.directService,dite_eq_right (ht a)]
  rw [he]
  refine ⟨h.recognize_size hd h.factorGens hc,?_⟩
  intro β Δ e r hr g hg
  have t := h.pull (Δ := Δ) e r hr
  exact t.recognize_loop (hd.pull e r hr) t.factorGens (fun z => hc (e z)) g hg

theorem prepare (hx : Data Γ u x) (hd : Num Γ d) (hD : ∀ a, 5 ≤ d a)
    (hw : Num Γ (fun a => workScale (d a))) :
    Word Γ (fun a => packet (w a) (service (w a) (aut a) (hs a) (ho a)) (u a)) := by
  let pred := fun a => (w a).order (Origin (w a)) ≤ Job.Seed.cap (d a) b
  have hb := cutoff b hd hD hw
  apply cases_word (P := pred) (h.order_test (fun a => Origin (w a)) h.factorGens hb)
  · let e := @Subtype.val α pred
    have t := h.reindex e
    have hc := t.regular (fun z => aut (e z)) (fun z => hs (e z)) (fun z => ho (e z))
      (hb.reindex e) (fun z => z.property)
    exact t.packetWord (hx.reindex e) (fun z => aut (e z)) (fun z => hs (e z))
      (fun z => ho (e z)) (hw.reindex e) hc
  · let e := @Subtype.val α (fun a => ¬pred a)
    have t := h.reindex e
    have hc := t.natural (fun z => aut (e z)) (fun z => hs (e z)) (fun z => ho (e z))
      (hd.reindex e) (fun z => z.property)
    exact t.packetWord (hx.reindex e) (fun z => aut (e z)) (fun z => hs (e z))
      (fun z => ho (e z)) (hw.reindex e) hc

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
