module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Plan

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

abbrev rowMember := D.formal.member

theorem rowMember_iff : ∀ g, D.rowMember g = true ↔ g ∈ D.K := D.formal.member_iff

variable [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hd : 5 ≤ d) (h : D.Respects) (v w : V)
    (s : List (C.labels.stabilizer i)) (hs : listGroup s = ⊤)

theorem merged :
    (D.enumerationLines e hd h v w s hs).answer = GeneratorCoset.merge
      ((D.branches s).map fun g => Result.shift D.K.subtype g (D.branch e hd h v w g).answer) := by
  change GeneratorCoset.merge (((D.branches s).map (Result.collect D.K
    (fun g => (D.branch e hd h v w g).replace (A.test_eq v w D.K g)))).map Prod.fst) = _
  rw [List.map_map]
  rfl

end GI.Vector.Affine.Frame.Coordinate.WideLabel
