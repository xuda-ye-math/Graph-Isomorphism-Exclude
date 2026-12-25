module

public import GIMachine.Quartic.Affine.Probe.Read

@[expose] public section

/-!
# The two affine orbit probes

Success at zero returns the specified shortened transporter. If zero
overflows and the target does not, the result is empty. Only two
overflows permit the large-orbit continuation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Probe

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

section Branches

variable {α : Type} {Γ : Context α} {p d m c : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a)) (hc : Num Γ c)
include h v hc

theorem completed (he : ∀ a, reps (x a) 0 (c a) ≠ none) :
    Word Γ (fun a => output (u a) ((x a).probe (c a))) := by
  choose R hR using fun a => Option.ne_none_iff_exists'.mp (he a)
  have hw := Nonprincipal.finish v x (fun a => raw (x a) (R a))
    (fun a => raw_exact (x a) (c a) (R a) (hR a)) h.degree (read_word h v hc R hR)
  exact ((Word.const _ [false]).append hw).congr fun a =>
    (source (x a) (u a) (c a) (R a) (hR a)).symm

theorem second (he : ∀ a, reps (x a) 0 (c a) = none) :
    Word Γ (fun a => output (u a) ((x a).probe (c a))) := by
  have ht := overflow_word h v hc (fun a => (x a).target) h.target
  refine cases_word ht ?_ ?_
  · exact (Word.const _ [true]).congr fun z =>
      (wide (x z.val) (u z.val) (c z.val) (he z.val) z.property).symm
  · exact (Word.const _ [false,false]).congr fun z =>
      (target (x z.val) (u z.val) (c z.val) (he z.val) z.property).symm

end Branches

theorem computes : Computes := by
  intro α Γ p d m hp P hP dec M u x c h v hc
  let Q := fun a => reps (x a) 0 (c a) = none
  have hz := Elimination.zero_row (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords.tests) h.width
  have hs := overflow_word h v hc (fun _ => 0) hz
  refine cases_word (P := Q) hs ?_ ?_
  · let f := @Subtype.val α Q
    exact second (h.reindex f) (fun z => v (f z)) (hc.reindex f) (fun z => z.property)
  · let f := @Subtype.val α (fun a => ¬Q a)
    exact completed (h.reindex f) (fun z => v (f z)) (hc.reindex f) (fun z => z.property)

end GI.RAM.First.Quartic.Inflation.Affine.Probe
