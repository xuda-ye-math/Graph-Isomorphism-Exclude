module

public import Isomorphism.SingleExponential.Chief.Render.Cell
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Stream
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Call

@[expose] public section

/-!
# The answer stream before scalar restoration

The membership test is the semantic test for the same subgroup used
by the shifted line comparison. Forgetting branch work counts gives
the ordered list of right translates.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.WideLabel

open GI.FiniteAlgebra.Dispatch Module

variable {p d b k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : C.Action i F V}
    (D : WideLabel A b)

variable (aux : GI.RAM.Auxiliary.SingleExponential.Solver) [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hd : 5 ≤ d) (h : D.Respects) (v w : V)
    (s : List (C.labels.stabilizer i)) (hs : listGroup s = ⊤)

theorem shortMerged :
    (D.shortLines aux e hd h v w s hs).answer = GeneratorCoset.merge
      ((D.branches s).map fun g => Result.shift D.K.subtype g (D.shortBranch aux e hd h v w g).answer) := by
  change GeneratorCoset.merge (((D.branches s).map (Result.collect D.K
    (fun g => (D.shortBranch aux e hd h v w g).replace (A.test_eq v w D.K g)))).map Prod.fst) = _
  rw [List.map_map]
  rfl

end GI.Vector.Affine.Frame.Coordinate.WideLabel

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open GI.RAM.Auxiliary.SingleExponential GI.FiniteAlgebra.Dispatch
open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev lineReply (aux : Solver) :=
  (z.atom r).shortDisplay.shortLines aux z.C.scalarBasis z.hd (z.atom r).shortDisplay_respects
    ((z.atom r).action.π z.y.source) ((z.atom r).action.π z.y.target)
    (z.atom r).gens (z.atom r).generated

def restoreTask (aux : Solver) : Restore.Task :=
  letI := z.C.fieldEquality
  Restore.task z.view (z.atom r).action (z.atom r).columns.quotientBasis z.C.scalarBasis
    z.y (z.lineReply r aux)

abbrev tails := (z.atom r).shortDisplay.branches (z.atom r).gens

abbrev lifted (aux : Solver) (g : (z.atom r).group) :=
  Result.shift (z.atom r).shortDisplay.K.subtype g (z.branch r aux g).answer

theorem merged (aux : Solver) : (z.restoreTask r aux).reply = GeneratorCoset.merge ((z.tails r).map (z.lifted r aux)) :=
  (z.atom r).shortDisplay.shortMerged aux z.C.scalarBasis z.hd (z.atom r).shortDisplay_respects
    ((z.atom r).action.π z.y.source) ((z.atom r).action.π z.y.target)
    (z.atom r).gens (z.atom r).generated

end Point
end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
