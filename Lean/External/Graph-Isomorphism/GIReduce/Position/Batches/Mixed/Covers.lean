module

public import GIReduce.Position.Batches.Mixed.Recursion

@[expose] public section

/-!
# Covering every small support by enlarged batches

Start with an invariant list of seed sets, for example the orbit
of a chosen batch. Enlarge each seed by each nonempty support of
size at most t and discard repetitions. The number of rows is at
most the seed count times (D+1)^t.
-/

namespace GI.Position.Batches.Mixed.Node

open Tables

universe u
variable {G P : Type} {ι F : Type*} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
  (N : Node.{u} G ι P F t)

theorem position_length : N.R.positions.length = N.degree := by
  have he : N.R.positions.toFinset = Finset.univ := by
    ext x
    simp [N.R.complete]
  rw [← List.toFinset_card_of_nodup N.R.distinct,he,Finset.card_univ]

theorem act_card (B : Finset N.X) (g : N.L) :
    ((subsets N.A.action).act B (N.η g)).card = B.card := by simp only [subsets,Finset.card_map]

theorem act_union (B I : Finset N.X) (g : N.L) :
    (subsets N.A.action).act (B ∪ I) (N.η g) =
      (subsets N.A.action).act B (N.η g) ∪ (subsets N.A.action).act I (N.η g) := by
  ext x
  rw [subsets_mem,Finset.mem_union,Finset.mem_union,subsets_mem,subsets_mem]

def supports : List (Finset N.X) :=
  (Tables.Subset.choices N.R.positions t).filter fun I => decide (0 < I.card)

theorem support_mem (I : Finset N.X) :
    I ∈ N.supports ↔ I.Nonempty ∧ I.card ≤ t := by
  rw [supports,List.mem_filter,Tables.Subset.mem_choices _ N.R.complete,decide_eq_true_eq,
    Finset.card_pos,and_comm]

theorem support_count : N.supports.length ≤ (N.degree+1)^t := by
  rw [← N.position_length]
  exact (List.length_filter_le _ _).trans (Tables.Subset.choices_length _ _)

variable (s : N.Rows)

def enlarged : List (Finset N.X) :=
  (((s.points ×ˢ N.supports).map (fun u => u.1 ∪ u.2))).dedup

theorem enlarged_mem (B : Finset N.X) :
    B ∈ N.enlarged s ↔ ∃ J ∈ s.points, ∃ I : Finset N.X,
      I.Nonempty ∧ I.card ≤ t ∧ J ∪ I = B := by
  rw [enlarged,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨⟨J,I⟩,h,rfl⟩
    obtain ⟨hj,hi⟩ := List.mem_product.mp h
    exact ⟨J,hj,I,((N.support_mem _).mp hi).1,((N.support_mem _).mp hi).2,rfl⟩
  · rintro ⟨J,hj,I,hi,ht,rfl⟩
    exact ⟨(J,I),List.mem_product.mpr ⟨hj,(N.support_mem _).mpr ⟨hi,ht⟩⟩,rfl⟩

def enlargedRows : N.Rows where
  points := N.enlarged s
  distinct := List.nodup_dedup _
  closed B hb g := by
    obtain ⟨J,hj,I,hi,ht,rfl⟩ := (N.enlarged_mem s B).mp hb
    refine (N.enlarged_mem s _).mpr ⟨_,s.closed J hj g,(subsets N.A.action).act I (N.η g),
      ?_,?_,(N.act_union J I g).symm⟩
    · exact Finset.card_pos.mp ((Finset.card_pos.mpr hi).trans_eq (N.act_card I g).symm)
    · exact (N.act_card I g).le.trans ht

variable (hs : ∃ J, J ∈ s.points)

def enlarge : N.Cover where
  p := N.enlargedRows s
  covers I hi ht := by
    obtain ⟨J,hj⟩ := hs
    exact ⟨J ∪ I,(N.enlarged_mem s _).mpr ⟨J,hj,I,hi,ht,rfl⟩,Finset.subset_union_right⟩
  active B hb := by
    obtain ⟨J,_,I,hi,_,rfl⟩ := (N.enlarged_mem s B).mp hb
    exact hi.mono Finset.subset_union_right

theorem enlarge_count :
    (N.enlarge s hs).p.points.length ≤ s.points.length * (N.degree+1)^t := by
  change (N.enlarged s).length ≤ _
  rw [enlarged]
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_map,List.length_product]
  exact Nat.mul_le_mul_left _ N.support_count

theorem enlarge_size {b : ℕ} (h : ∀ B ∈ s.points, B.card = b)
    (B : Finset N.X) (hb : B ∈ (N.enlarge s hs).p.points) :
    b ≤ B.card ∧ B.card ≤ b+t := by
  obtain ⟨J,hj,I,_,ht,rfl⟩ := (N.enlarged_mem s B).mp hb
  rw [← h J hj]
  exact ⟨Finset.card_le_card Finset.subset_union_left,
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left ht _)⟩

end GI.Position.Batches.Mixed.Node
