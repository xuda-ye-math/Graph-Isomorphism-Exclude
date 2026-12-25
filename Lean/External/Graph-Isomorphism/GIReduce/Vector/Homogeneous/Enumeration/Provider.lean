module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Provider

@[expose] public section

/-!
# Visible tables with short wreath questions

All positions may be used when asking for the intersection of two
wreath cosets. Subframe transport only needs the auxiliary degree to
be zero. The block count is already bounded in the type of each call.
-/

namespace GI.Vector.Homogeneous.Terminal.Enumeration

open GI.Faithful GI.Tables

variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates}

def NoExtra {α : Type} (q : Dialogue d r n G k α) : Prop :=
  ∀ f w, w ∈ q.requests f → w.val.extra.degree = 0

structure Match (r : Rates) (d n : ℕ) (R : Numbered k s G) (μ : G →* L)
    (t : Tables.Input G) where
  body : Dialogue d r n G k (Tables.Answer G)
  valid : Sound (fun z => Projected s μ z.val) body (t.Good s)
  priced : Priced R body
  plain : NoExtra body

abbrev MatchProvider (r : Rates) (d : ℕ) :=
  ∀ {G L : Type} [Group G] [Group L] {k s n : ℕ} (R : Numbered k s G)
    (μ : G →* L) (t : Tables.Input G), 5 ≤ d → d ≤ k → GammaHat d L →
      Visible μ t → t.measure R ≤ n → Match r d n R μ t

end GI.Vector.Homogeneous.Terminal.Enumeration
