module

public import GIReduce.Bound.Ordinary.Enlarge.Twin

@[expose] public section

/-!
# The paired linkage test always passes on these expansions

The isolated left patch is paired with the right identity and
conversely. Distinct kernels on one side force distinct labels.
No classification of the row images is used in this step.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

abbrev rows := (A.twin B).sides

theorem isolate_left (i : Fin k) (g : A.Pairs B) (hg : A.top B g = 1) :
    ∃ y : A.Pairs B, A.top B y = 1 ∧ g*y⁻¹ ∈ (A.rows B).rowKernel (Twin.tag 0 i) ∧
      ∀ j, (A.rows B).rowKernel j ≠ (A.rows B).rowKernel (Twin.tag 0 i) →
        y ∈ (A.rows B).rowKernel j := by
  obtain ⟨a,ha,hi,hj⟩ := A.isolated i (A.left B g) hg
  let y : A.Pairs B := ⟨(a,1),ha.trans B.read.map_one.symm⟩
  have hy : A.top B y = 1 := ha
  refine ⟨y,hy,?_,?_⟩
  · rw [A.left_row,map_mul,map_inv,hg,hy,inv_one,mul_one,map_mul,map_inv]
    exact ⟨rfl,hi⟩
  intro j
  obtain ⟨⟨r,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  change (A.rows B).rowKernel (Twin.tag r t) ≠ _ → _
  intro hn
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · exact (A.left_row B t y).mpr ⟨hy,hj t (fun e => hn (A.left_equal B _ _ e))⟩
  exact (A.right_row B t y).mpr ⟨hy,B.silent_one _⟩

theorem isolate_right (i : Fin k) (g : A.Pairs B) (hg : A.top B g = 1) :
    ∃ y : A.Pairs B, A.top B y = 1 ∧ g*y⁻¹ ∈ (A.rows B).rowKernel (Twin.tag 1 i) ∧
      ∀ j, (A.rows B).rowKernel j ≠ (A.rows B).rowKernel (Twin.tag 1 i) →
        y ∈ (A.rows B).rowKernel j := by
  obtain ⟨a,ha,hi,hj⟩ := B.isolated i (A.right B g) ((A.common B _).symm.trans hg)
  let y : A.Pairs B := ⟨(1,a),A.read.map_one.trans ha.symm⟩
  have hy : A.top B y = 1 := A.read.map_one
  refine ⟨y,hy,?_,?_⟩
  · rw [A.right_row,map_mul,map_inv,hg,hy,inv_one,mul_one,map_mul,map_inv]
    exact ⟨rfl,hi⟩
  intro j
  obtain ⟨⟨r,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  change (A.rows B).rowKernel (Twin.tag r t) ≠ _ → _
  intro hn
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · exact (A.left_row B t y).mpr ⟨hy,A.silent_one _⟩
  exact (A.right_row B t y).mpr ⟨hy,hj t (fun e => hn (A.right_equal B _ _ e))⟩

theorem independent : (A.rows B).FullClasses := by
  apply ((A.rows B).full_iff).mpr
  intro j g hg
  obtain ⟨⟨r,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · exact A.isolate_left B i g hg
  exact A.isolate_right B i g hg

theorem passes : (A.diagonal B).test = true := (A.diagonal B).test_exact.mpr (A.independent B)

end GI.Faithful.Linked.Presented.Side
