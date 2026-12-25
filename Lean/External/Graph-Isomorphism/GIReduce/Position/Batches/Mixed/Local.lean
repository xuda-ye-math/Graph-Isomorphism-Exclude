module

public import GIReduce.Position.Batches.Mixed.Search
public import GIReduce.Position.Batches.Mixed.Work

@[expose] public section

/-!
# A fixed local recursion with bounded rows

Every child position image is a section of the preceding one. The
size hypothesis is therefore needed only at the root. The fallback
case in the search permits the same total procedure to be applied
even when that hypothesis is unavailable.
-/

namespace GI.Position.Batches.Mixed

open Module BudgetTest Pick

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F]

namespace Node

variable (N : Node.{u} G ι P F t)

def selectedRows : N.Rows :=
  match h : N.search with
  | none => N.seeds (t^2)
  | some B => N.accepted B (List.find?_some h)

theorem selected_exists : ∃ B, B ∈ N.selectedRows.points := by
  unfold selectedRows
  split
  · exact ⟨_,N.seed_mem _⟩
  · exact ⟨_,N.accepted_center _ _⟩

theorem selected_size (B : Finset N.X) (hb : B ∈ N.selectedRows.points) :
    B.card = min N.degree (t^2) := by
  unfold selectedRows at hb
  split at hb
  · exact N.seed_size _ _ hb
  · exact N.accepted_card _ _ B hb

theorem selected_count (hg : SimpleBound t (N.A.outer N.η).range) (hd : N.degree ≤ 2^t) :
    N.selectedRows.points.length ≤ 2^(8*t^2) := by
  obtain ⟨B,hB⟩ := N.found hg hd
  unfold selectedRows
  split
  · rename_i h
    exact False.elim (by rw [hB] at h; contradiction)
  · exact N.accepted_count _ _

def selected := N.enlarge N.selectedRows N.selected_exists

theorem local_rows (hg : SimpleBound t (N.A.outer N.η).range) (hd : N.degree ≤ 2^t) :
    N.selected.p.points.length ≤ 2^(10*t^2) := by
  refine (N.enlarge_count _ _).trans ((Nat.mul_le_mul (N.selected_count hg hd)
    (Nat.pow_le_pow_left (show N.degree + 1 ≤ 2^(t+1) by
      rw [pow_succ]
      have : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
      omega) t)).trans ?_)
  rw [← pow_mul,← pow_add]
  have : t ≤ t^2 := Nat.le_self_pow (by decide) _
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem local_size (ht : 0 < t) (B : Finset N.X) (hb : B ∈ N.selected.p.points) :
    min N.degree (t^2) ≤ B.card ∧ B.card ≤ t^2+t ∧ charge B.card t ≤ localConstant*t^2 := by
  obtain ⟨h₁,h₂⟩ := N.enlarge_size N.selectedRows N.selected_exists N.selected_size B hb
  have h := h₂.trans (Nat.add_le_add_right (min_le_right _ _) _)
  exact ⟨h₁,h,local_price ht h⟩

end Node

namespace Recipe

variable [Fintype P] [DecidableEq P] [DecidableEq F]

noncomputable def locations : Recipe.{u} G ι P F t where
  cover N := N.selected
  basis N C i q _ := N.defaultCoefficients C.p i q

def Good (s : ℕ) (z : BoundedNode.{u} G ι P F t) : Prop :=
  z.val.degree ≤ s ∧ SimpleBound t (z.val.A.outer z.val.η).range

variable {s : ℕ}

theorem local_profile (ht : 0 < t) :
    (locations : Recipe.{u} G ι P F t).Profile (Good s) (t^2) (10*t^2) (localConstant*t^2) where
  count z hz := z.val.local_rows hz.2 z.property
  rows z _ := z.val.local_size ht

variable [DecidableEq G] [Finite G] [Finite F] (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t)

theorem inherit_good : (locations : Recipe.{u} G ι P F t).Inherited ops e ht (Good s) := by
  intro z hz w hw
  refine ⟨((locations.smaller_degree ops e ht z w hw).le.trans hz.1),?_⟩
  obtain ⟨i,q,h,he⟩ := locations.child_mem ops e ht z w hw
  rw [he]
  exact hz.2.section (z.val.section_of_parent _ i)

end Recipe
end GI.Position.Batches.Mixed
