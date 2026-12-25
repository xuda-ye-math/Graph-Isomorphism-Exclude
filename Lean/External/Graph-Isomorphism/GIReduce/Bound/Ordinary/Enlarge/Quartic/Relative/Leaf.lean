module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Actual
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Price
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Table

@[expose] public section

/-!
# Solving one chief vector pair

The full fourth power table uses the presentation of the current
subgroup. The returned generators and the scalar correction remain
in that subgroup, while the dialogue is on the original cover.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Principal

open GI.Faithful GI.Faithful.Ordinary.TopPrincipal GI.Bound GI.Tables GI.Quartic
open GI.Vector.Affine.Frame.Coordinate

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] {M N : Affine.Frame.{0,0} p P d} {μ : N.G →* L}
    {r : Rates} {wt ct : Monomial}

def leafWork (w : Monomial) := localWork.plus w

def leaf (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (T : TablesAt N μ n r (size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (i : Subframe N μ M) (hz : M.Bounds n) (C : M.Chief) (x : M.VectorPair) :
    Stage d n r (Relative.presentation N) μ x.Good
      ((leafWork wt).eval (workScale d) n) (ct.eval (Scales.mk d).P n) := by
  let U := C.actualTable hd main
  have hv := visible U.engine x (μ.comp i.into) i.fixed
    (i.fixed.trans (C.actualTable_fixed hd main))
  let a := T i hz (U.engine.input x) hv (measure U x hz)
  let b := a.map (result := x.Good) (finish C.simple x) (U.correct C.simple x)
  have hw := M.action.weight_pos (M.commutant_field C.simple C.positive)
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  exact (b.charge (Fourth.fee U.engine x)).widen
    ((Nat.add_le_add (fee hz U hd hw x) le_rfl).trans (Monomial.plus_eval _ _ (work_pos d) h₂))
    le_rfl

end GI.Vector.Homogeneous.Terminal.Principal
