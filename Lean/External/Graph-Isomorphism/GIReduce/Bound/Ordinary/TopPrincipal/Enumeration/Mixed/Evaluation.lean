module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Evaluation
public import GIReduce.Vector.Weights.Enumeration.Start

@[expose] public section

/-!
# Prime-field evaluation on a mixed subgroup

Keep the supplied coordinate subgroup and return the entire preimage
under its actual mixed action. The target vector is already at the
coordinate being tested.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Layout

open GI.Selection Vector.Enumeration

variable {X G ι : Type} [Group G] [Fintype X] [DecidableEq ι] (Y : Layout G X ι)

def omegaWeight :=
  omegaSum fun x => max 1 (Nat.clog 2 (Nat.card (Y.locals (Y.color x))))

def enumerationPrice (s : Scales) := price Y.omegaWeight (raised s)

end GI.Position.Batches.Mixed.Layout

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.Position.Batches GI.Position.Batches.Mixed Module GI.Primitive
open scoped GI.Position.Batches.Evaluation

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι} {K : Subgroup (C.labels.stabilizer i)}
    (D : A.Formal K Y ℓ) [DecidableEq P] [DecidableEq G] [Finite G]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (s : Scales) (hl : 0 < ℓ) (hd : 5 ≤ s.d) (hx : Fintype.card X ≤ s.d^10)
    (ht : ℓ ≤ 100000*s.r^2) (hg : Gamma s.d (Y.outer D.map.range.subtype).range)
    (v w : V)

omit [DecidableEq P] [DecidableEq G] [Finite G] [Algebra (ZMod p) F] in
theorem anchor_injective : Function.Injective D.presentation.domain.anchor :=
  fun _ _ h => congrArg (fun p : Y.Point => p.val.1) h

def enumerationTest : Dispatch.Result (A.test v w K 1) 0 (Y.enumerationPrice s) := by
  let : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let b := Evaluation.ordered e D.basis
  let D' := D.widen (Nat.le_add_right ℓ (height (Fintype.card X)))
  letI := D'.pointType
  let M := D'.evaluationNode b v w 1
  let prime := Basis.singleton (Fin 1) (ZMod p)
  let r := GI.Position.Batches.Mixed.Vector.Enumeration.enumerate M s
    D'.anchor_injective hl hd rfl hx ht hg prime
  let u := N.numbered.toPerm.comp ((C.labels.stabilizer i).subtype.comp K.subtype)
  have hu : Function.Injective u := N.numberedDomain.faithful.comp
    ((C.labels.stabilizer i).subtype_injective.comp K.subtype_injective)
  exact (M.pull u hu D'.φ D'.gens D'.generated D'.onto r).replace
    (D'.evaluationPreimage b v w 1)

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal
