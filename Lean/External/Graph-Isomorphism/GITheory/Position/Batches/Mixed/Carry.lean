module

public import GITheory.Position.Batches.Mixed.Split
public import GITheory.Position.Batches.Relabel

@[expose] public section

/-!
# Equivariance of the retained complement

Moving a batch preserves each complementary letter count separately.
Consequently it also moves the retained subset, so the full
complementary groups transform by conjugation.
-/

namespace GI.Position.Batches.Mixed.Layout

universe v

variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] (A : Layout G X ι) (B : Finset X) (g : A.ambient)

theorem move_fiber (i : ι) :
    A.fiber i \ (subsets A.action).act B g =
      (subsets A.action).act (A.fiber i \ B) g := by
  ext x
  rw [Finset.mem_sdiff,subsets_mem,subsets_mem,Finset.mem_sdiff]
  exact and_congr_left' (A.stable_fiber (A.color_eq g) i x).symm

theorem move_kept :
    A.kept ((subsets A.action).act B g) = (subsets A.action).act (A.kept B) g := by
  ext x
  rw [mem_kept,subsets_mem,subsets_mem,mem_kept,A.move_fiber]
  rw [show A.action g = g.val from rfl,A.color_eq g x]
  exact by simp only [subsets,Finset.card_map]

theorem carry (h : A.ambient) (hh : h ∈ A.complement B) :
    g⁻¹ * h * g ∈ A.complement ((subsets A.action).act B g) := by
  have he : (subsets A.action).act (A.kept ((subsets A.action).act B g)) g⁻¹ = A.kept B := by
    rw [A.move_kept,RightAction.act_inv]
  simpa only [inv_inv] using conjugate_within he hh

end GI.Position.Batches.Mixed.Layout
