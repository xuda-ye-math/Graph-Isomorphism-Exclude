module

public import Isomorphism.LogSquared.TableEngine

@[expose] public section

/-!
# A fixed table strategy with a visible quotient

The trivial cyclic subgroup suffices for full internal intersections.
Keep the actual kernel generators even when the action on the rows
has a larger kernel.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Matching
open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    (H : Hint d R μ)

def base (d : ℕ) (R : Numbered k s G) (μ : G →* L) (ho : Function.Surjective μ)
    (hc : GammaHat d L) (l : List G) (hl : listGroup l = μ.ker) : Hint d R μ where
  onto := ho
  bounded := hc
  relations := l
  invisible := hl
  lifts := []
  normal := by
    rw [show listGroup (([] : List G).map μ) = ⊥ by simp [listGroup]]
    infer_instance
  cyclic := by
    rw [show listGroup (([] : List G).map μ) = ⊥ by simp [listGroup]]
    infer_instance

abbrev rates := Row.Enumeration.publicRates 0

variable (main : CFSG) (hd : 5 ≤ d) (hk : d ≤ k)
    (hv : Visible μ t) (f : Replies d)

def solve : Script d (Tables.Answer G) :=
  play H (engine H main 0 hd hk hv le_rfl)

theorem solve_correct
    (hf : ∀ j ∈ (solve H main hd hk hv).requests f, j.Good (f j)) :
    t.Good s ((solve H main hd hk hv).run f) :=
  play_correct H _ f hf

theorem solve_price :
    Query.Within Internal.measure f (solve H main hd hk hv)
      (cap rates d s (t.measure R)) :=
  play_price H _ f (metered H main 0 hd hk hv le_rfl)

theorem solve_shape (j : Internal d) (hj : j ∈ (solve H main hd hk hv).requests f) :
    Reached d s j :=
  play_shape H (engine H main 0 hd hk hv le_rfl) f j hj

end GI.LogSquared.Matching
end
