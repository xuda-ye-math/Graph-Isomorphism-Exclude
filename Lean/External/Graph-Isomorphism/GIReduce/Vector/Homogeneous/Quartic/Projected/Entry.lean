module

public import GIReduce.Vector.Homogeneous.Quartic.Projected.Enlarge
public import GIReduce.Vector.Homogeneous.Quartic.Projected.Number

@[expose] public section

/-!
# Projected top cells and a lift at every matched row

Project the enlarged generators to the joint image and reduce them
there. A successful top value prescribes only the old permutation in
each original cell. Its remaining block movement is verified separately.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P] [Fintype I] [AttachmentOrder I]
    [DecidableEq P] [DecidableEq I] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)
    (a : I → I → N.Clipped) {y : N.VectorPair}

def projectCells (i j : I) : Tables.Answer (A.visible S).range :=
  Tables.shrink (A.projectNumbered S)
    ((A.projectEnlarge S i (a i j)).map (GeneratorCoset.project (A.visibleTop S)))

def projectEntries : Table (A.visible S).range I :=
  fun i j => answers (A.projectCells S a i j)

theorem projectCells_short (i j : I) :
    Tables.Compact (t + Fintype.card I) (A.projectCells S a i j) :=
  Tables.shrink_compact _ _

theorem projectEntries_iff (h : A.ExactCells S y a) (i j : I) (z : (A.visible S).range) :
    z ∈ A.projectEntries S a i j ↔
      (A.newBlocks S).act i z = j ∧ A.oldPart S z ∈ A.output '' answers (a i j).data := by
  have move : ∀ g ∈ answers (a i j).data, (A.onBlocks S).act i g = j := by
    rw [h i j]
    exact fun _ hg => hg.1
  rw [projectEntries,answers,projectCells,Tables.shrink_exact,projected_solutions]
  constructor
  · rintro ⟨g,hg,rfl⟩
    rw [A.newBlocks_apply,A.oldPart_apply]
    exact (A.projectEnlarge_iff S i j _ move g).mp hg
  obtain ⟨g,rfl⟩ := (A.visible S).rangeRestrict_surjective z
  intro hz
  rw [A.newBlocks_apply,A.oldPart_apply] at hz
  exact ⟨g,(A.projectEnlarge_iff S i j _ move g).mpr hz,rfl⟩

def projectPick (z : (A.visible S).range) (i : I) : N.G :=
  A.projectCellPick (a i ((A.newBlocks S).act i z)) (A.oldPart S z)

theorem projectPick_mem (h : A.ExactCells S y a) {z : (A.visible S).range}
    (hz : z ∈ Matches (A.newBlocks S) (A.projectEntries S a)) (i : I) :
    A.projectPick S a z i ∈ answers (a i ((A.newBlocks S).act i z)).data ∧
      A.output (A.projectPick S a z i) = A.oldPart S z :=
  A.projectCellPick_mem _ ((A.projectEntries_iff S a h i _ z).mp (hz i)).2

end GI.Vector.Homogeneous.Relative
