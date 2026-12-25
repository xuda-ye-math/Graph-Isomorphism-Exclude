module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

@[expose] public section

/-!
# The ordered fiber above the first center
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Position.Batches Ideals Aggregate Arrows

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} (A : Demand P R x y d)

open Classical in
def centerRows : List A.Index :=
  (List.finRange A.n).filter (fun z => decide (A.c z = A.c A.first))

abbrev centerCount : ℕ := (centerRows A).length

theorem mem_centerRows (z : A.Index) : z ∈ centerRows A ↔ A.c z = A.c A.first := by
  classical
  rw [centerRows,List.mem_filter,and_iff_right (List.mem_finRange _),decide_eq_true_eq]

theorem centerRows_nodup : (centerRows A).Nodup :=
  (List.nodup_finRange _).filter _

theorem centerCount_pos : 0 < centerCount A :=
  List.length_pos_of_mem ((mem_centerRows A A.first).mpr rfl)

theorem centerCount_le : centerCount A ≤ A.n :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

theorem centerCount_eq : centerCount A = (leafStab A).relIndex (centerStab A) := by
  classical
  have h : (centerRows A).toFinset =
      Finset.univ.filter (fun i : A.Index => A.c i = A.c A.first) := by
    ext z
    simp only [List.mem_toFinset,mem_centerRows,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [centerCount,← List.toFinset_card_of_nodup (centerRows_nodup A),h,← rootIncidence_eq A,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem centerMove (j : Fin (centerCount A)) (g : centerStab A) :
    ∃ t, (centerRows A).get t = A.action.act ((centerRows A).get j) g.val := by
  apply List.mem_iff_get.mp
  apply (mem_centerRows A _).mpr
  rw [A.rules.equivariance,(mem_centerRows A _).mp (List.get_mem _ _)]
  exact g.property

def centerAction : RightAction (centerStab A) (Fin (centerCount A)) where
  act j g := (centerMove A j g).choose
  act_one j := by
    apply (centerRows_nodup A).get_inj_iff.mp
    exact (centerMove A j 1).choose_spec.trans (A.action.act_one _)
  act_mul j g t := by
    apply (centerRows_nodup A).get_inj_iff.mp
    rw [(centerMove A j (g*t)).choose_spec,(centerMove A _ t).choose_spec,
      (centerMove A j g).choose_spec]
    exact A.action.act_mul _ _ _

def centerFiber : Fiber A (A.c A.first) (centerStab A) (centerCount A) where
  z := (centerRows A).get
  center j := (mem_centerRows A _).mp (List.get_mem _ j)
  action := centerAction A
  move j g := (centerMove A j g).choose_spec

theorem centerFiber_some (z : A.Index) (h : A.c z = A.c A.first) :
    ∃ j, (centerFiber A).z j = z :=
  List.mem_iff_get.mp ((mem_centerRows A z).mpr h)

theorem centerFiber_inj : Function.Injective (centerFiber A).z :=
  fun _ _ h => (centerRows_nodup A).get_inj_iff.mp h

theorem centerFiber_encode :
    List.ofFn (fun j => ((centerFiber A).z j).val) = (centerRows A).map Fin.val := by
  change List.ofFn (Fin.val ∘ (centerRows A).get) = _
  rw [← List.map_ofFn,List.ofFn_get]

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
