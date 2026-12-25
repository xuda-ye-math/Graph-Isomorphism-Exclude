module

public import GIReduce.LogSquared.Positions.OrderPick

@[expose] public section

/-! # Recover a generating list in fixed row and column order from any presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.Service.Domain.Ordered

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] (D : Domain G X)
variable (s : List G)

def row (i : Fin D.points.length) :=
  D.points.map (pick D (level D s i) (D.points.get i))

def table := (List.finRange D.points.length).flatMap (row D s)

theorem table_eq {t : List G} (he : listGroup s = listGroup t) :
    table D s = table D t := by
  have h : row D s = row D t := by
    funext i
    have e : listGroup (level D s i) = listGroup (level D t i) := by
      ext g
      unfold level
      rw [D.pointwise_iff,D.pointwise_iff,he]
    unfold row
    rw [show pick D (level D s i) (D.points.get i) = pick D (level D t i) (D.points.get i)
      from funext (pick_eq D _ e _)]
  rw [table,table,h]

theorem table_inside : listGroup (table D s) ≤ listGroup s := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (show g ∈ table D s from hg)
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
  exact ((D.pointwise_iff _ _ _).mp ((pick_spec D (level D s i) _ y).1)).1

theorem table_step {i : ℕ} (hi : i < D.points.length)
    (h : listGroup (level D s (i+1)) ≤ listGroup (table D s)) :
    listGroup (level D s i) ≤ listGroup (table D s) := by
  intro g hg
  let x := D.points[i]
  let y := D.ρ.act x g
  let w := pick D (level D s i) x y
  have hs := pick_spec D (level D s i) x y
  have hw : w ∈ listGroup (table D s) := by
    apply Subgroup.subset_closure
    exact List.mem_flatMap.mpr ⟨⟨i,hi⟩,List.mem_finRange _,List.mem_map.mpr ⟨y,D.covers y,rfl⟩⟩
  have ht : g * w⁻¹ ∈ listGroup (level D s (i+1)) := by
    refine (level_next D s hi _).mpr ⟨(listGroup _).mul_mem hg ((listGroup _).inv_mem hs.1),?_⟩
    rw [D.ρ.act_mul,← D.ρ.act_eq_iff]
    exact hs.2.trans (anchor_image D _ x hg)
  simpa using (listGroup _).mul_mem (h ht) hw

theorem generated : listGroup (table D s) = listGroup s := by
  refine le_antisymm (table_inside D s) ?_
  suffices ∀ m i : ℕ, i + m = D.points.length →
      listGroup (level D s i) ≤ listGroup (table D s) by
    simpa only [level_zero] using this D.points.length 0 (Nat.zero_add _)
  intro m
  induction m with
  | zero =>
    intro i hi g hg
    rw [Nat.add_zero] at hi
    subst i
    rw [last_level D s hg]
    exact (listGroup _).one_mem
  | succ m ih =>
    intro i hi
    exact table_step D s (by omega) (ih (i+1) (by omega))

end GI.Service.Domain.Ordered
end
