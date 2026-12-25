module

public import GIMachine.Quartic.Affine.Height.Profiles.Logic
public import GIMachine.Quartic.Affine.Height.Profiles.Sets

@[expose] public section

/-!
# Comparing the images of candidate profiles

The tests are performed on elements of the original class. Each
comparison is a finite conjunction or disjunction of permutation
tests. No hypothesis on the isomorphism type of the group is used.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Profile

open Formula Image GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart.Letters

variable {α β : Type} {Γ : Context α} {Δ : Context β} {v : α → Atom.View}
    {s : ∀ a, List (v a).G} {g t x y : ∀ a, (v a).G}
    (hn : Num Γ (fun a => (v a).n))
    (hl : Shown Γ v s) (hx : Seen Γ v x) (hy : Seen Γ v y)

include hn hl hx hy

theorem tracks (ht : Seen Γ v t) :
    Num Γ (fun a => bit (Detect.tracks (s a) (x a) (y a) (t a))) := by
  have hc := product hn (product hn hy hx) (inverse hn hy)
  apply allOn hn hl (fun a z => Apart z (t a) → Apart z (y a * x a * (y a)⁻¹) → Apart z (x a))
  intro δ Ξ e r hr z hz
  have hm := hn.pull e r hr
  exact implies (apart hm hz (ht.pull (Δ := Ξ) e r hr))
    (implies (apart hm hz (hc.pull (Δ := Ξ) e r hr))
      (apart hm hz (hx.pull (Δ := Ξ) e r hr)))

theorem contains (hg : Seen Γ v g) (ht : Seen Γ v t) :
    Num Γ (fun a => bit (t a ∈ Detect.rename.act (point (s a) (x a) (y a)) (g a))) := by
  have h : Num Γ (fun a => bit (∃ z ∈ s a, Detect.tracks (s a) (x a) (y a) z ∧
      (conjugate (v a).G).act z (g a) = t a)) := by
    apply someOn hn hl (fun a z => Detect.tracks (s a) (x a) (y a) z ∧
      (conjugate (v a).G).act z (g a) = t a)
    intro δ Ξ e r hr z hz
    have hm := hn.pull e r hr
    have hc := tracks hm (shown_pull (Δ := Ξ) hl e r hr)
      (hx.pull (Δ := Ξ) e r hr) (hy.pull (Δ := Ξ) e r hr) hz
    have hu := move hm hz (hg.pull (Δ := Ξ) e r hr)
    exact bit_and hc (equal hm hu (ht.pull (Δ := Ξ) e r hr))
  exact h.congr fun _ => congrArg bit (propext (moved_mem ..).symm)

theorem moved_equal {b : ∀ a, (v a).G} (hg : Seen Γ v g) (hb : Seen Γ v b) :
    Num Γ (fun a => bit (Detect.rename.act (point (s a) (x a) (y a)) (g a) =
      Detect.rename.act (point (s a) (x a) (y a)) (b a))) := by
  let P := fun a (z : (v a).G) => Detect.tracks (s a) (x a) (y a) z →
    (conjugate (v a).G).act z (g a) ∈ Detect.rename.act (point (s a) (x a) (y a)) (b a)
  have h : Num Γ (fun a => bit (∀ z ∈ s a, P a z)) := by
    apply allOn hn hl P
    intro δ Ξ e r hr z hz
    have hm := hn.pull e r hr
    have hu := shown_pull (Δ := Ξ) hl e r hr
    have hs := hx.pull (Δ := Ξ) e r hr
    have hv := hy.pull (Δ := Ξ) e r hr
    exact implies (tracks hm hu hs hv hz)
      (contains hm hu hs hv (hb.pull (Δ := Ξ) e r hr) (move hm hz (hg.pull (Δ := Ξ) e r hr)))
  apply h.congr
  intro a
  simp only [P,equal_moved,moved_mem]

theorem moved_matches :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun a => Detect.rename (G := (v a).G))
      (fun a => point (s a) (x a) (y a)) (fun a => (v a).act) := by
  intro δ Ξ e r hr g b hg hb
  exact moved_equal (hn.pull e r hr) (shown_pull (Δ := Ξ) hl e r hr)
    (hx.pull (Δ := Ξ) e r hr) (hy.pull (Δ := Ξ) e r hr) (g := g) (b := b) hg hb

end GI.RAM.First.Quartic.Inflation.Affine.Height.Profile
