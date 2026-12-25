module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Stage
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Provider
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Tables

@[expose] public section

/-!
# A single table service for all recursive subframes

The class bound applies to the target of the quotient map. It need not
hold for the invisible subgroup. A single bound on the size of the input
table controls every answer on every subframe.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables GI.Bound GI.Quartic

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] {r r' : Rates}
    (A : MatchProvider r d) (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (μ : N.G →* L) (hd : 5 ≤ d) (hg : GammaHat d L) (hn : N.Bounds n)
    (m : Monomial)
    (hb : (bits r m).eval (Scales.mk d).P n ≤ r'.localPrice.bits.eval (Scales.mk d).P n)

def tablesRaw :
    TablesAt N μ n r' (m.eval (Scales.mk d).P n) (rawWork r m d n)
      ((calls r m).eval (Scales.mk d).P n) :=
  fun {M} i _ t hv ht =>
    stageRaw i hn m le_rfl
      (A (Relative.presentation M) (μ.comp i.into) t hd (Nat.le_add_right _ _) hg hv ht) hb

def tables :
    TablesAt N μ n r' (m.eval (Scales.mk d).P n)
      ((work r m).eval (workScale d) n) ((calls r m).eval (Scales.mk d).P n) :=
  fun {M} i _ t hv ht =>
    stage i hd hn m le_rfl
      (A (Relative.presentation M) (μ.comp i.into) t hd (Nat.le_add_right _ _) hg hv ht) hb

end GI.Vector.Homogeneous.Terminal.Lift
