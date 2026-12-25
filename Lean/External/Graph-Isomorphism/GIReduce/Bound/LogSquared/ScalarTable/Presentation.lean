module

public import GIReduce.Bound.LogSquared.ScalarTable.Kernel
public import GIReduce.Bound.Inflation.Direct
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Relative

@[expose] public section

/-!
# A cyclic presentation on the original permutation cover

Use the full linear kernel and restrict it to the kernel of the
short action. A second run on the whole group gives all lifts of
the silent cyclic subgroup in the joint image.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Homogeneous.Terminal GI.Faithful
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
open GI.Vector.Homogeneous

def invisible (l : List N.G) := N.domain.reduce
  (N.π.kernelList (RightAction.ofPerm A.val.map) N.points (List.finRange _) l)

theorem invisible_eq (l : List N.G) :
    listGroup (invisible A l) = listGroup l ⊓ A.val.map.ker := by
  rw [invisible,N.domain.reduce_eq,N.π.kernelList_correct _ _ _ _ List.mem_finRange
    (N.π.sum_base_of_faithful _ _ _ N.full N.faithful _),RightAction.toPerm_ofPerm]

theorem lift_eq : listGroup ((invisible A N.gens).map (joint A)) = Hidden A := by
  rw [listGroup_map,invisible_eq,N.generated,top_inf_eq]
  exact lifts A

theorem bounded (hd : d ≤ k) (ha : A.val.size ≤ k) : GammaHat k (paired A).range :=
  (Wreath.product_class (GammaHat.perm (by simpa using ha)) (N.bounded.increase hd)).subgroup _

def hint (hs : N.action.Simple) (hn : 0 < N.dimension) (hd : d ≤ k)
    (ha : A.val.size ≤ k) : Hint k (Relative.presentation N) (joint A) where
  onto := (paired A).rangeRestrict_surjective
  bounded := bounded A hd ha
  relations := invisible A (Radical.Linear.kernel N)
  invisible := by rw [invisible_eq,Radical.Linear.exact_kernel,joint_kernel]
  lifts := invisible A N.gens
  normal := by rw [lift_eq]; infer_instance
  cyclic := by rw [lift_eq]; exact cyclic A hs hn

end GI.LogSquared.ScalarTable
