module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic

@[expose] public section

/-!
# Terminal table interface at the true class degree

The permutation cover is allowed to have a larger class parameter.
No order, solvability or cyclicity hypothesis concerns its invisible
kernel. The row action and every cell must descend to the same image.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables

abbrev MatchProvider (r : Rates) (d : ℕ) :=
  ∀ {G L : Type} [Group G] [Group L] {k s n : ℕ} (R : Numbered k s G)
    (μ : G →* L) (t : Tables.Input G), 5 ≤ d → d ≤ k → GammaHat d L →
      Visible μ t → t.measure R ≤ n → Match r d n R μ t

end GI.Vector.Homogeneous.Terminal
