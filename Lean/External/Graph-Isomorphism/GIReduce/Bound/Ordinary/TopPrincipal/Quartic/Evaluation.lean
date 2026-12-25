module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Evaluation
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Local

@[expose] public section

/-!
# Prime-field line tests on an ordinary coordinate

The same upper bound applies to the internal requests of a mixed test
regardless of the coordinate lengths. The two original bases determine both
matrix bases. Scalar recovery keeps its original width and price.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.Position.Batches GI.Position.Batches.Mixed Module
open scoped GI.Position.Batches.Evaluation

variable {p d t ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι}
    (D : A.Formal ⊤ Y ℓ) [DecidableEq P] [DecidableEq G] [Finite G]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)

open GI.Primitive

def evaluationLinesOfGamma (hg : Gamma d (Y.outer D.map.range.subtype).range)
    (v w : V) : Dispatch.Result (A.lines v w) 0 (localRequestBound (Fintype.card X) ℓ) := by
  let : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let b := Evaluation.ordered e D.basis
  let D' := D.widen (Nat.le_add_right ℓ (height (Fintype.card X)))
  letI := D'.pointType
  let M := D'.evaluationNode b v w 1
  have hs : Pick.SimpleBound ℓ (M.A.outer M.η).range := Pick.SimpleBound.gamma hg hd
  let prime := Basis.singleton (Fin 1) (ZMod p)
  let r := M.localSolve prime hl le_rfl hs
  let K : Subgroup (C.labels.stabilizer i) := ⊤
  let u := N.numbered.toPerm.comp ((C.labels.stabilizer i).subtype.comp K.subtype)
  have hu : Function.Injective u := N.numberedDomain.faithful.comp
    ((C.labels.stabilizer i).subtype_injective.comp K.subtype_injective)
  let z := (M.pull u hu D'.φ D'.gens D'.generated D'.onto r).replace
    ((D'.evaluationPreimage b v w 1).trans (A.test_eq v w K 1))
  exact (Dispatch.Result.embed 1 z).replace
    (Set.inter_eq_self_of_subset_left fun _ _ => Subgroup.mem_top _)

def evaluationLocalLines (hg : GammaHat d N.G) (v w : V) :
    Dispatch.Result (A.lines v w) 0 (localRequestBound (Fintype.card X) ℓ) :=
  D.evaluationLinesOfGamma e hl hd (D.gamma v w 1 hg) v w

def evaluationLocalEntry [DecidableEq F] [Finite F]
    (hg : GammaHat d N.G) (x : N.VectorPair) :
    C.Local x i (localRequestBound (Fintype.card X) ℓ + D.n + (k+1)^30) :=
  A.entry D.basis e x hg
    (D.evaluationLocalLines e hl hd hg (A.π x.source) (A.π x.target))

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

