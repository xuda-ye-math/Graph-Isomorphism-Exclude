module

public import Isomorphism.SingleExponential.Chief.Render.Task
public import Isomorphism.SingleExponential.Chief.Render.Separation
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Reorder

@[expose] public section

/-!
# Scalar recovery followed by reordering

Compression uses the original relative presentation. Reordering then
preserves the entire reply, including the order of all generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev rowNumber := Restore.numbered (z.C.jointChart z.main) (z.C.jointOrder z.main r)

variable (aux : GI.RAM.Auxiliary.SingleExponential.Solver)

abbrev selected := (z.atom r).shortEntry aux z.hd z.y

theorem relative :
    Solvable.reply (z.restoreTask r aux).act
      (Tables.shrink (z.rowNumber r) (z.restoreTask r aux).answer) =
    Solvable.reply (z.rowAct r) (z.selected r aux).reply := by
  let := z.C.fieldEquality
  exact Restore.relative z.view (z.atom r).action (z.atom r).columns.quotientBasis
    z.C.scalarBasis z.y (z.lineReply r aux)

theorem reindexed :
    Solvable.reply (z.rowAct r) (z.selected r aux).reply =
    Solvable.reply (z.restricted r) (z.fixed aux r) :=
  Restore.reordered z.u (z.C.jointChart z.main) (z.C.jointOrder z.main) z.y r (z.selected r aux)

theorem precise :
    Solvable.reply (z.restoreTask r aux).act
      (Tables.shrink (z.rowNumber r) (z.restoreTask r aux).answer) =
    Solvable.reply (z.restricted r) (z.fixed aux r) :=
  (z.relative r aux).trans (z.reindexed r aux)

end Point
end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
