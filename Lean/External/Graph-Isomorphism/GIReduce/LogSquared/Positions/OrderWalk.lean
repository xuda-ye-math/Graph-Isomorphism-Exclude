module

public import GIReduce.LogSquared.Positions.OrderTarget

@[expose] public section

/-! # Refine a coset by one image at a time, independently of its original generators -/

noncomputable section
set_option autoImplicit false
namespace GI.Service.Domain.Ordered

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] (D : Domain G X)
variable (s : List G)

def level (i : ℕ) := D.pointwise (D.points.take i) s

theorem level_zero : listGroup (level D s 0) = listGroup s := by
  ext g
  simp [level,D.pointwise_iff]

theorem level_next {i : ℕ} (hi : i < D.points.length) (g : G) :
    g ∈ listGroup (level D s (i+1)) ↔ g ∈ listGroup (level D s i) ∧
      D.ρ.act D.points[i] g = D.points[i] := by
  unfold level
  rw [D.pointwise_iff,D.pointwise_iff,List.take_succ_eq_append_getElem hi]
  simp only [List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq,and_assoc]

theorem last_level {g : G} (hg : g ∈ listGroup (level D s D.points.length)) : g = 1 := by
  have e := ((D.pointwise_iff _ _ _).mp hg).2
  rw [List.take_length] at e
  apply D.faithful
  ext x
  rw [map_one,Equiv.Perm.one_apply,RightAction.toPerm_apply]
  exact (D.ρ.act_eq_iff x x g).mp (e x (D.covers x))

def walk (u : G) : ℕ → G
  | 0 => u
  | i+1 => if hi : i < D.points.length then
      step D (level D s i) D.points[i] (walk u i)
    else walk u i

def slice (u : G) (i : ℕ) := RightSet (listGroup (level D s i)) (walk D s u i)

theorem slice_zero (u : G) : slice D s u 0 = RightSet (listGroup s) u := by
  rw [slice,walk,level_zero]

theorem slice_next {i : ℕ} (hi : i < D.points.length) (u : G) (g : G) :
    g ∈ slice D s u (i+1) ↔ g ∈ slice D s u i ∧
      D.ρ.act D.points[i] g = target D (level D s i) D.points[i] (walk D s u i) := by
  have h := step_spec D (level D s i) D.points[i] (walk D s u i)
  rw [slice,slice,walk,dite_eq_left hi,mem_rightSet,level_next D s hi,
    rightSet_eq_of_mem h.1,mem_rightSet,← h.2,D.ρ.act_mul,← D.ρ.act_eq_iff]
  exact and_congr_right fun _ => eq_comm

theorem slice_eq {t : List G} {u v : G} (he : RightSet (listGroup s) u =
    RightSet (listGroup t) v) {i : ℕ} (hi : i ≤ D.points.length) :
    slice D s u i = slice D t v i := by
  induction i with
  | zero => rw [slice_zero,slice_zero,he]
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    ext g
    rw [slice_next D s hi,slice_next D t hi,h,target_eq D _ h]

def least (u : G) := walk D s u D.points.length

theorem least_mem (u : G) : least D s u ∈ RightSet (listGroup s) u := by
  suffices ∀ i ≤ D.points.length, slice D s u i ⊆ RightSet (listGroup s) u from
    this _ le_rfl (mem_rightSet_self _ _)
  intro i hi
  induction i with
  | zero => rw [slice_zero]
  | succ i ih =>
    exact fun g hg => ih (Nat.le_of_succ_le hi) ((slice_next D s hi u g).mp hg).1

theorem least_eq {t : List G} {u v : G} (he : RightSet (listGroup s) u =
    RightSet (listGroup t) v) : least D s u = least D t v := by
  have hm : least D s u ∈ slice D t v D.points.length := by
    rw [← slice_eq D s he le_rfl]
    exact mem_rightSet_self _ _
  exact mul_inv_eq_one.mp (last_level D t (mem_rightSet.mp hm))

end GI.Service.Domain.Ordered
end
