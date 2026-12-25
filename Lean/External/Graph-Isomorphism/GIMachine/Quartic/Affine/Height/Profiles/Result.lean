module

public import GIMachine.Quartic.Affine.Height.Profiles.Tracks
public import GIMachine.Quartic.Affine.Height.Profiles.Classes

@[expose] public section

/-!
# Uniform RAM test for an alternating profile certificate

Try every noncommuting pair in the capped conjugacy class. The same
test is performed on all input groups, including those that have
no alternating model. The acceptance bit is exactly the output of
the abstract detector, even on overflow and repeated profiles.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Height.Compute

namespace Profile

variable {α β : Type} {Γ : Context α} {Δ : Context β} {v : α → Atom.View}
    {s : ∀ a, List (v a).G} {g t x y : ∀ a, (v a).G}
    (hn : Num Γ (fun a => (v a).n))
    (hs : Shown Γ v s) {k : α → ℕ} (hk : Num Γ k) {l : ∀ a, List (v a).G}
    (hl : Shown Γ v l)

include hn hs hk hl

theorem onePair (hx : Seen Γ v x) (hy : Seen Γ v y) :
    Num Γ (fun a => bit (x a * y a ≠ y a * x a ∧
      Detect.smallOrbit Detect.rename (point (l a) (x a) (y a)) (s a) (k a) = true)) :=
  bit_and (bit_not (commutes hn hx hy))
    (smallOrbit hn hs hk (fun a => Detect.rename (G := (v a).G))
      (fun a => point (l a) (x a) (y a)) (moved_matches hn hl hx hy))

theorem anySecond (hx : Seen Γ v x) :
    Num Γ (fun a => bit (∃ y ∈ l a, x a * y ≠ y * x a ∧
      Detect.smallOrbit Detect.rename (point (l a) (x a) y) (s a) (k a) = true)) := by
  apply someOn hn hl (fun a y => x a * y ≠ y * x a ∧
    Detect.smallOrbit Detect.rename (point (l a) (x a) y) (s a) (k a) = true)
  intro δ Ξ e r hr y hy
  exact onePair (hn.pull e r hr) (shown_pull (Δ := Ξ) hs e r hr) (hk.pull e r hr)
    (shown_pull (Δ := Ξ) hl e r hr) (hx.pull (Δ := Ξ) e r hr) hy

theorem anyPair :
    Num Γ (fun a => bit ((Detect.points (l a)).any
      (fun p => Detect.smallOrbit Detect.rename p (s a) (k a)) = true)) := by
  let P := fun a (x : (v a).G) => ∃ y ∈ l a, x*y ≠ y*x ∧
    Detect.smallOrbit Detect.rename (point (l a) x y) (s a) (k a) = true
  have he : Num Γ (fun a => bit (∃ x ∈ l a, P a x)) := by
    apply someOn hn hl P
    intro δ Ξ e r hr x hx
    exact anySecond (hn.pull e r hr) (shown_pull (Δ := Ξ) hs e r hr) (hk.pull e r hr)
      (shown_pull (Δ := Ξ) hl e r hr) hx
  exact he.congr fun a => congrArg bit (propext (any_point (l a) (s a) (k a)).symm)

end Profile

theorem profiles : Profiles := by
  intro α Γ v s k g hn hs hk hg
  have hc := ((hk.mul hk).mul hk).congr fun a => by
    show k a * k a * k a = k a ^ 3
    rw [pow_succ,pow_two]
  exact Profile.anyPair hn hs hk (Profile.classes hn hs hc (g := g) hg)

end GI.RAM.First.Quartic.Inflation.Affine.Height
