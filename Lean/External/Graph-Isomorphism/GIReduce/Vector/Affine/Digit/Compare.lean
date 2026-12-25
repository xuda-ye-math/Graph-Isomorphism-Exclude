module

public import GIReduce.Vector.Affine.Digit.Color
public import GIReduce.Vector.Affine.Digit.Cosets
public import GIReduce.Vector.Affine.Assembly.Pull

@[expose] public section

/-!
# One short-domain scalar restart

Color both copies of the digit coset space and solve their transporter.
The answer contains every exact solution. A successful answer cuts out
a strictly smaller subgroup because the source marking is nonconstant.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

namespace Problem.Violation

variable {T : C.Problem v} (z : T.Violation)

def tests (w : N.V) (hw : C.agree w v) :=
  Vector.ofFn fun i : z.Point =>
    let y := z.test w hw (z.reps.get i)
    (y.answer.isSome,y.work)

def bits (w : N.V) (hw : C.agree w v) (i : z.Point) := ((z.tests w hw).get i).1

theorem bits_iff (w : N.V) (hw : C.agree w v) (g : T.S) :
    z.bits w hw (z.pos g) ↔ z.marked w g := by
  change ((z.tests w hw)[(z.pos g).val]).1 = true ↔ _
  rw [tests,Vector.getElem_ofFn]
  exact (z.test_iff _ _ _).trans (z.same _ _ _ (z.belongs g))

def testsCost (w : N.V) (hw : C.agree w v) :=
  ∑ i : z.Point, ((z.tests w hw).get i).2

theorem tests_bound (w : N.V) (hw : C.agree w v) :
    z.testsCost w hw ≤ (max 1 d * N.dimension) * (N.dimension+1)^30 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ z.degree)
  have h (i : z.Point) : ((z.tests w hw).get i).2 ≤ (N.dimension+1)^30 := by
    change ((z.tests w hw)[i.val]).2 ≤ _
    rw [tests,Vector.getElem_ofFn]
    exact z.test_bound _ _ _
  simpa only [testsCost,Point,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

def allowed := Digit.align (z.bits v (fun _ => rfl)) (z.bits T.target T.compatible)

variable (E : Short.Engine)

def compare : Option (GeneratorCoset T.S) × ℕ :=
  (N.restrict T.gens).solve z.action.toPerm E z.allowed

theorem compare_iff (k : T.S) :
    k ∈ answers (z.compare E).1 ↔
      ∀ g : T.S, z.marked v g ↔ z.marked T.target (g*k) := by
  erw [compare,solve_exact,Set.mem_preimage,allowed,Digit.align_iff]
  have hv : C.agree v v := fun _ => rfl
  change (∀ i : z.Point, z.bits v hv i =
    z.bits T.target T.compatible ((z.action.toPerm k)⁻¹ i)) ↔ _
  simp only [z.action.inv_toPerm_apply]
  rw [z.onto.forall]
  simp only [z.position,Bool.eq_iff_iff,z.bits_iff]

theorem complete_answer (k : T.S) (hk : N.action.act k.val v = T.target) :
    k ∈ answers (z.compare E).1 :=
  (z.compare_iff E k).mpr fun g => z.necessary g k hk

theorem strict {b : GeneratorCoset T.S} (h : (z.compare E).1 = some b) :
    listGroup b.generators ≠ ⊤ := by
  intro ht
  have he (k : T.S) : ∀ g : T.S, z.marked v g ↔ z.marked T.target (g*k) := by
    apply (z.compare_iff E k).mp
    rw [h]
    exact mem_rightSet.mpr (ht.ge (Subgroup.mem_top _))
  apply z.proper
  intro g
  have hm := (he g 1).mp z.one
  rw [one_mul] at hm
  exact (he 1 g).mpr (by rwa [mul_one])

end Problem.Violation
end Restriction
end GI.Vector.Affine.Frame
