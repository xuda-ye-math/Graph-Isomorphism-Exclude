module

public import GITheory.Auxiliary.Projection.Algebra
public import GITheory.Auxiliary.Projection.Stop

@[expose] public section

/-!
# A final unit test at a common space

Every exact pair acts on the common space by invertible matrices.
If the target fails to generate the whole right module, it cannot
be the image of the source.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Stage

variable [Finite (RowEnd F V)] {S : Stage A.operators B.operators x}

theorem Live.allowed (e : S.Live y) {p : A.Pair} {q : B.Pair}
    (h : push (push x (A.matrix p)) (B.matrix q) = y) :
    p ∈ A.allowed S.U ∧ q ∈ B.allowed S.W := by
  obtain ⟨hp,hq⟩ := e.retain _ _ (A.mat_mem _) (B.mat_mem _) h
  exact ⟨S.left.detect _ (A.mat_mem _) hp,S.right.detect _ (B.mat_mem _) hq⟩

theorem Live.right_space (e : S.Live y) (hs : S.Stable)
    {p : A.Pair} {q : B.Pair} (h : push (push x (A.matrix p)) (B.matrix q) = y) :
    space S.D x = space S.D y := by
  obtain ⟨hp,hq⟩ := e.allowed h
  have hd : (A.matrix p).val ∈ S.D := mem_generated (A.mat_mem _) hp
  have he : (B.matrix q).val ∈ S.E := mem_generated (B.mat_mem _) hq
  have hw : space S.D x = space S.E x := (S.common hs).2.1.symm.trans hs.1
  rw [← h,swap (S.comm _ hd _ he),internal_unit hd]
  apply le_antisymm
  · apply space_le
    have hm := (move_space (S.flip.cross.right S.U) (B.mat_mem q)
      (x := x) (y := push x (B.matrix q)⁻¹)).mpr
      (show push x (B.matrix q)⁻¹ ∈ space S.D x by
        rw [hw]; exact push_space (inverse_mem _ he) (gen _ _))
    rwa [inv_push] at hm
  · apply space_le
    rw [hw]
    exact push_space he (gen _ _)

theorem Live.reject (e : S.Live y) (hs : S.Stable) (h : space S.D x ≠ space S.D y) :
    A.solutions B x y = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨g,l⟩ ⟨u,v,hv⟩
  exact h (e.right_space hs hv)

end Stage

end GI.Auxiliary.Projection
