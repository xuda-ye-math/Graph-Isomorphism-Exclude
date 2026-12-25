module

public import GIReduce.Bound.Layers.Fiber
public import GIReduce.Bound.Cyclic.Ordinary
public import GIReduce.Bound.Cyclic.Packet

@[expose] public section

/-!
# A single question over the terminal quotient

The packet is built directly from the original cosets, appending the
terminal denominator generators once. The preceding affordable layers
are never encoded as nested questions.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer GI.Tables

variable {d k N : ℕ} (t : TopQuestion d) (B : Slice t.J)

abbrev quotient : t.Source →* Wreath B.cover.denote (Fin t.q) :=
  Wreath.map _ B.cover.project

def relations : List t.Source := Wreath.kerGenerators t.q B.gens

theorem relations_exact : listGroup (t.relations B) = (t.quotient B).ker :=
  Wreath.kerGenerators_exact _ _ B.cover.project (B.generated.trans B.cover.ker_project.symm)

theorem quotient_surjective : Function.Surjective (t.quotient B) :=
  Wreath.map_surjective _ B.cover.project_surjective

theorem relations_bound : (t.relations B).length ≤ t.measure^3 := by
  have hd := t.degree_le
  rw [relations,Wreath.kerGenerators_length]
  exact Size.mul (Size.one (by omega : t.q ≤ t.measure))
    (B.length.trans (Nat.pow_le_pow_left (by omega) 2))

variable (h : t.J.cover.denominator ≤ B.group)

def segment : TopQuestion d where
  J := B.enlarge h
  q := t.q
  positive := t.positive
  short := t.short
  left := Adjust.enlarge (t.relations B) t.left
  right := Adjust.enlarge (t.relations B) t.right
  left_full := by
    change (t.quotient B).ker ≤ listGroup (t.left.generators ++ t.relations B)
    rw [listGroup_append,t.relations_exact]
    exact le_sup_right
  right_full := by
    change (t.quotient B).ker ≤ listGroup (t.right.generators ++ t.relations B)
    rw [listGroup_append,t.relations_exact]
    exact le_sup_right

theorem segment_empty : (t.segment B h).J.cyclicLifts = [] := rfl

theorem segment_measure : (t.segment B h).measure ≤ t.measure ^ 26 := by
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hd := t.degree_le
  have hr := t.relation_bound 1
  have hl := t.lists_le
  have hn := Nat.le_self_pow (by decide : 2 ≠ 0) t.measure
  rw [show 26 = 2*13 from rfl,pow_mul]
  refine Size.intersection _ (t.min_measure.trans hn) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change t.J.degree + 1 ≤ _
    omega
  · change t.q + 1 ≤ _
    omega
  · rw [packet,List.length_map]
    change t.J.cover.generators.length ≤ _
    omega
  · rw [packet,List.length_map]
    exact B.length.trans (Nat.pow_le_pow_left (by omega) 2)
  · rw [packet,List.length_map,t.segment_empty]
    exact Nat.zero_le _
  · simp only [packet,Packet.rows,List.length_map]
    change (t.left.generators ++ t.relations B).length ≤ _
    rw [List.length_append,← pow_mul]
    exact Size.up h₂ (Size.plus h₂ (Size.one (by omega)) (t.relations_bound B)) (by decide)
  · simp only [packet,Packet.rows,List.length_map]
    change (t.right.generators ++ t.relations B).length ≤ _
    rw [List.length_append,← pow_mul]
    exact Size.up h₂ (Size.plus h₂ (Size.one (by omega)) (t.relations_bound B)) (by decide)

theorem segment_order : (t.segment B h).J.order ≤ t.J.order := by
  rw [TopBase.order_eq,TopBase.order_eq]
  let f := t.J.cover.descend B.cover.project (h.trans B.cover.ker_project.ge)
  apply Nat.card_le_card_of_surjective f
  intro y
  obtain ⟨g,rfl⟩ := B.cover.project_surjective y
  exact ⟨t.J.cover.project g,rfl⟩

theorem segment_small (hs : SmallIndex k N t) (he : t.J.cyclicLifts = []) :
    SmallIndex k (N^26) (t.segment B h) := by
  refine ⟨(t.segment_measure B h).trans (Nat.pow_le_pow_left hs.1 _),?_⟩
  have hle : (t.segment B h).J.subgroup.index ≤ t.J.subgroup.index := by
    rw [← TopBase.cyclicIndex_eq,← TopBase.cyclicIndex_eq,
      (t.segment B h).J.empty_index (t.segment_empty B h),t.J.empty_index he]
    exact t.segment_order B h
  exact (Nat.clog_mono_right 2 hle).trans (hs.2.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.clog_mono_right _ (Nat.le_self_pow (by decide) _)) _) _))

end GI.Faithful.TopQuestion
