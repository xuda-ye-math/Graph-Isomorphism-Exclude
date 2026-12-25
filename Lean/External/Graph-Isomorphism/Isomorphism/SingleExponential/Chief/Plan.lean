module

public import Isomorphism.SingleExponential.Chief.Atoms.Display
public import Isomorphism.SingleExponential.Chief.Mixed.Test
public import GIReduce.Table.SingleExponential.Cells
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Order

@[expose] public section

/-!
# The ordered chart with the single-exponential mixed test

Each branch translates the target by the actual representative. The
inner dispatch retains the full mixed price and generator reply. The
enclosing chart counts one invocation of this installed formula at
each reached entry.
-/

noncomputable section

open GI.RAM.Auxiliary.SingleExponential

namespace GI.Vector.Affine.Frame.Coordinate.WideLabel

open GI.Faithful.Ordinary.Elementary.Completion.Ticket GI.FiniteAlgebra
open GI.FiniteAlgebra.Transport GI.Position.Batches GI.Primitive Module
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

variable {p d b k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : C.Action i F V}
    (D : WideLabel A b) (aux : Solver) [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (hd : 5 ≤ d) (h : D.Respects) (v w : V)

abbrev shortPrice := price D.layout.omegaWeight (Mixed.Vector.Enumeration.raised
  (adaptive d N.dimension)).d

def shortBranch (g : C.labels.stabilizer i) : Dispatch.Result (A.test v w D.K g) 0 D.shortPrice := by
  let R := D.formal.singleExponentialTest aux e (adaptive d N.dimension)
    ((vectorLimit_pos d).trans_le (adaptive_limit _ _)) (hd.trans (adaptive_ge d _))
    (D.degree hd) le_rfl (adaptive_gamma (D.relativeBound h).gamma) v (A.ρ.act g⁻¹ w)
  refine R.replace ?_
  ext u
  simp only [Chart.Action.test,Set.mem_ofPred_eq,inv_one,A.ρ.act_one]

variable (s : List (C.labels.stabilizer i)) (hs : listGroup s = ⊤)

def shortLines : Dispatch.Result (A.lines v w) 0 (N.dimension^838 * D.shortPrice) := by
  have hw := tails_spec D.K D.formal.member D.formal.member_iff s (N.dimension^838) hs D.index
  exact (Dispatch.Result.gather D.K
    (fun g => (D.shortBranch aux e hd h v w g).replace (A.test_eq v w D.K g))
    (D.branches s) hw.2 (A.closed v w)).relax (Nat.mul_le_mul_right _ hw.1)

variable [DecidableEq F] [Finite F] (x : N.VectorPair)

def shortResult :=
  A.recover D.formal.basis e x (D.shortLines aux e hd h (A.π x.source) (A.π x.target) s hs)

def shortInstalled {cost : ℕ} (hc : 1 ≤ cost) : C.Local x i cost :=
  let z := C.relativeDispatch x i (D.shortResult aux e hd h s hs x)
  ⟨z.reply,z.exact,z.short,1,hc⟩

end GI.Vector.Affine.Frame.Coordinate.WideLabel

namespace GI.Vector.Affine.Frame.Chief

open GI.SingleExponential GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (aux : Solver) (hd : 5 ≤ d) (main : GI.CFSG.Factors)

section

variable [Nontrivial N.V]

def AtomRow.shortEntry {C : N.Chief} (z : C.AtomRow) (x : N.VectorPair) :
    (C.jointChart z.main).Local x z.row (cellLimit 1 d N.dimension) :=
  letI := C.fieldEquality
  z.shortDisplay.shortInstalled aux C.scalarBasis hd z.shortDisplay_respects z.gens z.generated x
    (by rw [cellLimit,pow_one]; exact Nat.mul_pos (work_pos d) (Nat.succ_pos _))

def shortPlan : Chart.Plan N (cellLimit 1 d N.dimension) where
  chart := C.jointChart main
  setup := 1
  limit := by rw [cellLimit,pow_one]; exact Nat.mul_pos (work_pos d) (Nat.succ_pos _)
  localSolve x i := (show C.AtomRow from ⟨main,i⟩).shortEntry aux hd x

def shortOrderedPlan : Chart.Plan N (cellLimit 1 d N.dimension) where
  chart := C.orderedChart main
  setup := (C.shortPlan aux hd main).setup
  limit := (C.shortPlan aux hd main).limit
  localSolve x i := (C.jointChart main).reorderedLocal (C.jointOrder main) x i
    ((C.shortPlan aux hd main).localSolve x (C.jointOrder main i))

end

@[instance_reducible] def shortCells : GI.SingleExponential.Cells 1 where
  solve D hd main :=
    letI := D.nontrivial
    ⟨D.shortOrderedPlan aux hd main,D.ordered_relative main⟩

variable [Nontrivial N.V]

set_option maxHeartbeats 800000 in
theorem shortMatrix (x : N.VectorPair) (i j : Fin (C.jointRows main).length) :
    letI := shortCells aux
    (C.singleExponentialTable hd main).matrix x i j =
      ((C.jointChart main).solve x (C.jointOrder main i) (C.jointOrder main j)
        (C.shortPlan aux hd main).localSolve).reply.data :=
  (C.jointChart main).reordered_cell (C.jointOrder main) x i j (C.shortPlan aux hd main).localSolve

end GI.Vector.Affine.Frame.Chief
