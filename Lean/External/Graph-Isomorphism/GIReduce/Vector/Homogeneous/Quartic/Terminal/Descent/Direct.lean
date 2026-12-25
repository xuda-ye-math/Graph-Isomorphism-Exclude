module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Dispatch
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Direct

@[expose] public section

/-!
# Direct affine descent

The visible nonprincipal table replaces the exceptional automorphism
service. Both versions of the simple screen have the same call count.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Descent

open GI.Faithful GI.Tables GI.Bound GI.Quartic GI.Vector.Affine.Job.Seed

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {wp cp wt ct : Monomial}

def directWork (wp wt : Monomial) := work (Nonprincipal.directWork wp wt)

def directScreens (hd : 5 ≤ d) (A : PrincipalAt N μ n r wp cp)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) :
    Simple N μ n r (Nonprincipal.directWork wp wt) (Nonprincipal.simpleCalls cp ct) :=
  fun i x h hn hs _ => Nonprincipal.simpleDirect hd T i h hs (A i h hn hs) x

def directDispatch (hd : 5 ≤ d) (hn : N.Bounds n) (h : μ.ker ≤ N.action.left.ker)
    (l : List N.G) (hl : listGroup l = μ.ker) (ls : l.length ≤ Fintype.card P ^ 2)
    (A : PrincipalAt N μ n r wp cp)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) (y : N.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((directWork wp wt).eval (workScale d) n) ((combinedCalls cp ct).eval (Scales.mk d).P n) :=
  solve hd hn h l hl ls (directScreens hd A T) y

end GI.Vector.Homogeneous.Terminal.Descent
