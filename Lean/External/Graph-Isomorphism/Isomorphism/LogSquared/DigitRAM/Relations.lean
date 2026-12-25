module

public import Isomorphism.LogSquared.DigitRAM.Fiber

@[expose] public section

/-! # The corrected nonzero-vector stabilizer presents the exact joint quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

def reply := (adjust hs (probe x) (some (lifts A))).data
def rels := ((reply A hs x).map GeneratorCoset.generators).getD []

theorem exact : answers (reply A hs x) = ((ScalarTable.joint A).ker : Set N.G) := by
  have h := valid_of_subset (probe x) (lifts A) (projective A x)
  rw [reply,Frame.Coordinate.adjust,dite_eq_left h,compress_exact]
  erw [Valid.answer,Dispatch.Result.shift_exact,(h.run hs).correct,h.solutions hs,
    Dispatch.Result.shifted_hits]
  change (probe x).solutions ∩ (lifts A).solutions = _
  rw [kernel,joint_kernel]
  ext g
  change (N.action.act g x.source = x.source ∧ g ∈ A.val.map.ker) ↔
    g ∈ N.action.left.ker ∧ g ∈ A.val.map.ker
  exact ⟨fun ⟨u,v⟩ => ⟨(detects A hs x v).mp u,v⟩,
    fun ⟨u,v⟩ => ⟨(detects A hs x v).mpr u,v⟩⟩

theorem generated : listGroup (rels A hs x) = (ScalarTable.joint A).ker := by
  have h : answers (reply A hs x) = RightSet (ScalarTable.joint A).ker (1 : N.G) := by
    rw [exact]
    ext g
    rw [mem_rightSet,inv_one,mul_one]
    rfl
  cases e : reply A hs x with
  | none =>
    rw [e] at h
    exact False.elim (show (1 : N.G) ∈ answers (none : Option (GeneratorCoset N.G)) from
      h.ge (mem_rightSet_self _ _))
  | some z =>
    rw [e] at h
    rw [rels,e]
    exact ((rightSet_eq_iff _ _ z.rep (1 : N.G)).mp h).1

def hint {m : ℕ} (R : Numbered m m N.G) (hd : d ≤ k) (ha : A.val.size ≤ k) :
    Hint k R (ScalarTable.joint A) where
  onto := (paired A).rangeRestrict_surjective
  bounded := ScalarTable.bounded A hd ha
  relations := rels A hs x
  invisible := generated A hs x
  lifts := invisible A N.gens
  normal := by rw [lift_eq]; infer_instance
  cyclic := by rw [lift_eq]; exact ScalarTable.cyclic A hs x.positive

end GI.LogSquared.DigitRAM.Fiber
end
