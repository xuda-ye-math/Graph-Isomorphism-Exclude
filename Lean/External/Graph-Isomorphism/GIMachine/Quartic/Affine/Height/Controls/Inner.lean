module

public import GIMachine.Quartic.Affine.Height.Controls.Candidates

@[expose] public section

/-!
# The inner branch returns its ordered witness

The successful image can be reused as the value of an extended
projection. The control test itself only needs its presence bit.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Controls

open Formula Image GI.Height.Compute

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (F : ∀ a, Subgroup (v a).G) [∀ a, (F a).Normal]
    (s : ∀ a, List (F a)) (hs : ∀ a, listGroup (s a) = ⊤)
    (y : ∀ a, MapAt ((v a).restrict (F a))) (hn : Num Γ (fun a => (v a).n))
    (hsrc : Shown Γ (fun a => (v a).restrict (F a)) s)
    (hy : Known Γ (fun a => (v a).restrict (F a)) s y)
    (g : ∀ a, (v a).G) (hg : Scan.Table Γ (fun a => (v a).act (g a)))

include hs hn hsrc hy hg

set_option maxHeartbeats 400000 in
theorem innerRows :
    Shown Γ (fun a => target (y a)) (fun a =>
      (inner (y a).p (Extension.twist (y a).p (g a)) (s a) (y a).domain).toList) :=
  first (G := fun a => F a) (fun a => target (y a)) s
    (fun a => (y a).p) (fun a => Extension.twist (y a).p (g a)) hy.degree hy.images
    (twisted v F s hs y hn hsrc hy g hg s hsrc)
    (fun a => Orbit.candidates (y a).p (Extension.twist (y a).p (g a)) (s a) (y a).domain)
    (candidates v F s hs y hn hsrc hy g hg)

theorem innerBit :
    Num Γ (fun a => bit ((inner (y a).p (Extension.twist (y a).p (g a))
      (s a) (y a).domain).isSome = true)) :=
  success (fun a => target (y a))
    (fun a => inner (y a).p (Extension.twist (y a).p (g a)) (s a) (y a).domain)
    (innerRows v F s hs y hn hsrc hy g hg)

theorem innerValue :
    Scan.Table Γ (fun a => (target (y a)).act ((inner (y a).p
      (Extension.twist (y a).p (g a)) (s a) (y a).domain).getD 1)) :=
  Atom.Probe.defaultOne (fun a => target (y a))
    (fun a => inner (y a).p (Extension.twist (y a).p (g a)) (s a) (y a).domain)
    hy.degree (innerRows v F s hs y hn hsrc hy g hg)

end GI.RAM.First.Quartic.Inflation.Affine.Height.Controls
