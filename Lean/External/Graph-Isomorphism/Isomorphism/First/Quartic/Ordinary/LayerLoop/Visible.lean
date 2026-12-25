module

public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Extended
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Site

@[expose] public section

/-!
# Installing a uniform routine in the visible ordinary controller

The external arms and their physical programs are arbitrary here.
Only the structural layer field of the controller is prescribed.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source.NextWide

variable {ok : Source → Prop} (h : NextWide ok) (m : ℕ)

include h

theorem visible :
    ∃ r : Routine, ∀ (a : Site) (c : Controller), c.layers = r → ok a.source →
      a.VisibleLayers m visibleFormat c a.source.wideSize := by
  obtain ⟨r,run⟩ := NextWide.compile h m
  refine ⟨r,?_⟩
  intro a c he ha
  unfold Site.VisibleLayers
  rw [he]
  exact run a.source ha a.path (visibleFormat.visibleInput a.j.measure)
    (visibleFormat.visibleOutput a.j.measure a.answer) rfl

theorem visible_le :
    ∃ r : Routine, ∀ (a : Site) (c : Controller), c.layers = r → ok a.source →
      ∀ N, a.source.wideSize ≤ N → a.VisibleLayers m visibleFormat c N := by
  obtain ⟨r,run⟩ := visible h m
  refine ⟨r,?_⟩
  intro a c he ha N hn
  obtain ⟨n,trace,paid⟩ := run a c he ha
  exact ⟨n,trace,paid.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source.NextWide
