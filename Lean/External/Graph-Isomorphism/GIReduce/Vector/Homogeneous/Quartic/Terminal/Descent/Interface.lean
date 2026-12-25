module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Frame
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Compose
public import GIReduce.Bound.Ordinary.Elementary.Bounds
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Simple affine calls in the root dialogue

The simple procedure runs on its current restricted group. Requests
and their measurements always use the root permutation cover.
-/

namespace GI.Vector.Homogeneous.Terminal.Descent

open GI.Faithful GI.Tables GI.Bound GI.Quartic

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L]

abbrev Simple (N : Affine.Frame.{0,0} p P d) (μ : N.G →* L) (n : ℕ) (r : Rates)
    (w c : Monomial) :=
  ∀ {M : Affine.Frame.{0,0} p P d} (i : Subframe N μ M) (x : Affine.Job M),
    M.Bounds n → 0 < M.dimension → M.action.Simple → i.Silent x →
    Stage d n r (Relative.presentation N) μ x.Good
      (w.eval (workScale d) n) (c.eval (Scales.mk d).P n)

def rate (w : Monomial) := (Monomial.mk 256 256).plus w

def work (w : Monomial) := (Monomial.mk 0 7).product (rate w)

def calls (c : Monomial) := (Monomial.mk 0 6).product c

end GI.Vector.Homogeneous.Terminal.Descent
