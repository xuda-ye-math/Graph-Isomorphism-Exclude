module

public import GIReduce.Vector.Affine.Principal.Branches

@[expose] public section

/-!
# Ordered local image solvers for the quartic principal leaf

The output of a local algorithm may depend on its enumeration order.
Only its solution set is prescribed. The pullback, right translation,
ordered merge and final generator reduction use the actual local output.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful

structure Images where
  run : ∀ {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0,0} p P d} (C : M.LetterCover) (_v _w : M.V),
    Option (GeneratorCoset C.letters.Product)
  correct : ∀ {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0,0} p P d} (C : M.LetterCover) (v w : M.V),
    answers (run C v w) = answers (C.imageAnswer v w)

namespace Images

def original : Images where
  run C v w := C.imageAnswer v w
  correct _ _ _ := rfl

variable (A : Images) {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0,0} p P d} (C : M.LetterCover) (v w : M.V)

def answer := C.lifts.pullAnswer 1 (A.run C v w)

theorem answer_exact : answers (A.answer C v w) = answers (C.answer v w) := by
  let s := RightSet (listGroup (asMembers C.H C.gens rfl)) (1 : C.H)
  have ht : s = Set.univ := by
    ext g
    rw [show s = _ from rfl,mem_rightSet,asMembers_generated]
    exact iff_of_true (Subgroup.mem_top _) trivial
  have hs (z : Option (GeneratorCoset C.letters.Product)) : answers z ⊆ C.project '' s := by
    rw [ht,Set.image_univ,Set.range_eq_univ.mpr C.onto]
    exact Set.subset_univ _
  exact (C.lifts.pullAnswer_exact 1 _ (hs (A.run C v w))).trans
    ((congrArg (fun t => s ∩ C.project ⁻¹' t) (A.correct C v w)).trans
      (C.lifts.pullAnswer_exact 1 _ (hs (C.imageAnswer v w))).symm)

def branch (r : M.G) :
    Dispatch.Result {g : C.H | g.val * r ∈ M.projectiveSet v w} 0 1 where
  answer := A.answer C v (M.action.act r⁻¹ w)
  correct := (A.answer_exact _ _ _).trans (C.branch v w r).correct
  work := 1
  bound := le_rfl

def result : Dispatch.Result (M.projectiveSet v w) 0 (C.index * 1) :=
  let h : TernaryClosed (M.projectiveSet v w) :=
    fun _ _ _ hg hh hk => M.action.adjoint.subspaces.act_ternary hg hh hk
  let t := Dispatch.Result.gather C.H (A.branch C v w) _ C.representative_spec.2 h
  (t.relax (Nat.mul_le_mul_right _ C.representative_spec.1)).shorten
    M.π M.points M.faithful M.full

def merged := (A.result C v w).answer

theorem exact : answers (A.merged C v w) = M.projectiveSet v w := (A.result C v w).correct

theorem original_eq : original.merged C v w = (C.merged v w).answer := by
  change (GeneratorCoset.merge
    ((C.representatives.map (Dispatch.Result.collect C.H (original.branch C v w))).map
      Prod.fst)).map _ =
    (GeneratorCoset.merge
    ((C.representatives.map (Dispatch.Result.collect C.H (C.branch v w))).map
      Prod.fst)).map _
  rw [List.map_map,List.map_map]
  rfl

end Images
end GI.Vector.Affine.Frame
