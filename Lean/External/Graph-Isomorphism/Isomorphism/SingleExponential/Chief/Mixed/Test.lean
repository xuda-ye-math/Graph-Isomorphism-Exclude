module

public import Isomorphism.SingleExponential.Chief.Mixed.Observe

@[expose] public section

/-!
# Pricing the executed root and taking its full preimage
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential GI.Selection

open GI.FiniteAlgebra GI.Primitive Module
open GI.Position.Batches.Mixed.Vector.Enumeration

variable {G P ι : Type} {m ℓ p : ℕ} [Group G] [DecidableEq ι] [Fact p.Prime]
    [Fintype P] [DecidableEq P] [DecidableEq G] [Finite G]
    (aux : Solver)
    (N : Node.{0} G ι P (ZMod p) (ℓ+height m)) (s : Scales)
    (hi : Function.Injective N.R.domain.anchor) (hl : 0 < ℓ)
    (hd : 5 ≤ s.d) (hm : N.degree = m) (hx : m ≤ s.d^10)
    (ht : ℓ ≤ 100000*s.r^2) (hg : Gamma s.d N.initialGroup)

def run : Dispatch.Result N.solutions 0
    (price (omegaSum (N.width N.localWidths)) (raised s).d) := by
  let A := rootGuide N s hi hl hd hm hx ht hg
  let z : Vector.State.{0} G P (ZMod p) A.W :=
    ⟨N,N.start,le_rfl,N.localWidths_valid A.W.positive⟩
  let e := Basis.singleton (Fin 1) (ZMod p)
  let ops := Operations.ofFieldBasis.{0} P e
  let out := z.execute e (aux p) ops
  refine ⟨out.answer,out.sound,z.executedRequests e (aux p) ops,?_⟩
  rw [add_zero,zero_add,mul_one]
  exact (z.execute_bound e (aux p) ops rfl).2.2.2

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.Position.Batches GI.Position.Batches.Mixed Module GI.Primitive
open scoped GI.Position.Batches.Evaluation
open GI.RAM.Auxiliary.SingleExponential
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι} {K : Subgroup (C.labels.stabilizer i)}
    (D : A.Formal K Y ℓ) [DecidableEq P] [DecidableEq G] [Finite G]
    [Algebra (ZMod p) F] (aux : Solver) (e : Basis (Fin k) (ZMod p) F)
    (s : Scales) (hl : 0 < ℓ) (hd : 5 ≤ s.d) (hx : Fintype.card X ≤ s.d^10)
    (ht : ℓ ≤ 100000*s.r^2) (hg : Gamma s.d (Y.outer D.map.range.subtype).range)
    (v w : V)

def singleExponentialTest : Dispatch.Result (A.test v w K 1) 0
    (price Y.omegaWeight (Vector.Enumeration.raised s).d) := by
  let : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let b := Evaluation.ordered e D.basis
  let D' := D.widen (Nat.le_add_right ℓ (height (Fintype.card X)))
  letI := D'.pointType
  let M := D'.evaluationNode b v w 1
  let r := run aux M s D'.anchor_injective hl hd rfl hx ht hg
  let u := N.numbered.toPerm.comp ((C.labels.stabilizer i).subtype.comp K.subtype)
  have hu : Function.Injective u := N.numberedDomain.faithful.comp
    ((C.labels.stabilizer i).subtype_injective.comp K.subtype_injective)
  exact (M.pull u hu D'.φ D'.gens D'.generated D'.onto r).replace
    (D'.evaluationPreimage b v w 1)

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open GI.Primitive Module EvaluationRAM GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential

variable {x : EvaluationRAM.Cell} {s : Scales} (aux : Solver) (h : Admissible x s)

abbrev inner :=
  letI := x.widened.pointType
  run aux x.node s x.widened.anchor_injective x.positive h.degree rfl h.count h.depth h.gamma

abbrev test := x.D.singleExponentialTest aux x.e s x.positive h.degree h.count h.depth h.gamma
  x.source x.target

theorem root_answer :
    (root aux h).answer = Pullback.reply x.act (inner aux h).answer := rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
