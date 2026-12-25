module

public import GIReduce.Bound.Height.Align.Translate
public import GIReduce.Bound.Height.Align.Side

@[expose] public section

/-!
# A layer and its ambient row source

The chosen enlarged denominator lies between the current nonabelian
part and the full witness. A raw correlated answer gives a concrete
ambient list and two sides. All three lists are bounded quadratically,
without any validity assumption on the answer.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

structure Stage (b : Bool) where
  slice : Slice j.base
  exactTop : F.top.ker = F.kernel
  thin : slice.group ≤ F.Total
  part : (F.partSlice (some b)).group ≤ slice.group

namespace Stage

variable {F} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group))

theorem full : j.cover.denominator ≤ s.slice.group :=
  (F.partSlice_full (some b)).trans s.part

abbrev first : List j.cover.group := s.slice.firstList w
abbrev second : List j.cover.group := s.slice.secondList w

def source : F.RowSource where
  generators := j.base.domain.reduce (s.slice.firstList w ++ s.slice.gens)
  exactTop := s.exactTop

theorem source_length : (s.source w).generators.length ≤ j.degree^2 := by
  have h := j.base.domain.reduce_bound (s.slice.firstList w ++ s.slice.gens)
  rw [Fintype.card_fin] at h
  exact h

theorem source_left : (s.source w).D = listGroup (s.first w) ⊔ s.slice.group := by
  change listGroup (j.base.domain.reduce (s.slice.firstList w ++ s.slice.gens)) =
    listGroup (s.slice.firstList w) ⊔ s.slice.group
  rw [Service.Domain.reduce_eq,listGroup_append,s.slice.generated]

theorem source_right : (s.source w).D = listGroup (s.second w) ⊔ s.slice.group :=
  (s.source_left w).trans (s.slice.common_group w)

theorem slice_le : s.slice.group ≤ (s.source w).D :=
  le_sup_right.trans (s.source_left w).ge

theorem contains : (s.source w).Contains b :=
  fun _ hw => s.slice_le w (s.part hw)

def offset : (s.source w).S :=
  ⟨⟨s.slice.shift w,s.slice_le w (s.slice.shift_mem w)⟩,
    ((s.source w).kernel_iff _).mpr (F.witnessSlice_le (s.thin (s.slice.shift_mem w)))⟩

def left : ((s.source w).presented b).Side :=
  (s.source w).side b (s.first w) (le_sup_left.trans (s.source_left w).ge)
    ((s.source_left w).le.trans (sup_le_sup_left s.thin _))

def right : ((s.source w).presented b).Side :=
  (s.source w).side b (s.second w) (le_sup_left.trans (s.source_right w).ge)
    ((s.source_right w).le.trans (sup_le_sup_left s.thin _))

theorem left_length : (s.left w).generators.length ≤ j.degree^2 :=
  ((s.source w).side_length _ _ _ _).le.trans (s.slice.firstList_bound w)

theorem right_length : (s.right w).generators.length ≤ j.degree^2 :=
  ((s.source w).side_length _ _ _ _).le.trans (s.slice.secondList_bound w)

theorem left_aligned : (s.source w).Aligned b (s.left w) :=
  (s.source w).side_aligned _ _ _ _

theorem right_aligned : (s.source w).Aligned b (s.right w) :=
  (s.source w).side_aligned _ _ _ _

end Stage
end GI.Faithful.Ordinary.Frame
