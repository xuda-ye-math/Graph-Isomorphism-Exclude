module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Mixed
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Node

@[expose] public section

/-!
# Mixed tests in the genuine coordinate stabilizer

The subgroup maps onto the mixed image. A paired permutation sift
returns the full preimage, including the kernel invisible on positions.
The original linear action is used again when testing the scalar.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches.Mixed Module

variable {p d t t' k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {K : Subgroup (C.labels.stabilizer i)}
    {Y : Layout G X ι} (D : A.Formal K Y t)

def widen (h : t ≤ t') : A.Formal K Y t' where
  positions := D.positions
  complete := D.complete
  distinct := D.distinct
  localList := D.localList
  full := D.full
  sizes x := (D.sizes x).trans (Nat.pow_le_pow_right (by decide) h)
  ambient := D.ambient
  ambient_top := D.ambient_top
  map := D.map
  gens := D.gens
  generated := D.generated
  model := D.model
  one := D.one
  disjoint := D.disjoint
  factor := D.factor
  n := D.n
  basis := D.basis

variable [DecidableEq P] [DecidableEq G] [Finite G] [DecidableEq F] [Finite F]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F) (aux : Auxiliary.Solver.{0,0} F)
    (v w : V) (g : C.labels.stabilizer i) (s : Scales) (a b : ℕ)
    (hd : 5 ≤ s.d) (hg : Gamma s.d (D.node v w g).initialGroup)
    (hD : Fintype.card X ≤ s.d^10) (hp : Fintype.card X ≤ 2^t)
    (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)

def compute : Dispatch.Result (A.test v w K g) 0 ((D.node v w g).tariff s a b) := by
  letI := D.pointType
  let M := D.node v w g
  let r := M.execute s a b hd hg hD hp ht ht' e aux
  let u := N.numbered.toPerm.comp ((C.labels.stabilizer i).subtype.comp K.subtype)
  have hu : Function.Injective u := N.numberedDomain.faithful.comp
    ((C.labels.stabilizer i).subtype_injective.comp K.subtype_injective)
  exact (M.pull u hu D.φ D.gens D.generated D.onto r).replace
    (Set.ext (D.same v w g))

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal
