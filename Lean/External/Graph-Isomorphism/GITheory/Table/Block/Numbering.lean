module

public import GITheory.Table.Layer
public import GITheory.Group.Blocks.Closure

@[expose] public section

/-!
# Numbering the classes of an invariant equivalence relation

Encode a class by its finite set of members, remove repeated codes and
use positions in the resulting list as parent labels. The representative
of a code is its first position in the original list of point codes.
-/

namespace GI.Tables.BlockIndex

variable {n : ℕ} (r : Setoid (Fin n)) [DecidableRel r.r]

def code (x : Fin n) := Finset.univ.filter fun y => r.r x y

theorem code_iff (x y : Fin n) : y ∈ code r x ↔ r x y := by simp [code]

theorem code_eq (x y : Fin n) : code r x = code r y ↔ r x y := by
  constructor
  · intro h
    rw [← code_iff, h, code_iff]
  · intro h
    ext z
    rw [code_iff, code_iff]
    exact ⟨r.trans (r.symm h), r.trans h⟩

abbrev labels := (List.finRange n).map (code r)

abbrev distinct := (labels r).dedup

abbrev count := (distinct r).length

def index (x : Fin n) : Fin (count r) :=
  ⟨(distinct r).idxOf (code r x),
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr
      (List.mem_map.mpr ⟨x, List.mem_finRange _, rfl⟩))⟩

theorem get_index (x : Fin n) : (distinct r).get (index r x) = code r x :=
  List.getElem_idxOf (index r x).isLt

theorem index_eq (x y : Fin n) : index r x = index r y ↔ r x y := by
  rw [← (List.nodup_dedup (labels r)).get_inj_iff]
  exact ((congrArg₂ Eq (get_index r x) (get_index r y)).to_iff).trans (code_eq r _ _)

def first (i : Fin (count r)) : Fin (labels r).length :=
  ⟨(labels r).idxOf ((distinct r).get i),
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mp (List.get_mem (distinct r) i))⟩

def representative (i : Fin (count r)) : Fin n :=
  ⟨(first r i).val, by simpa only [labels, List.length_map, List.length_finRange]
    using (first r i).isLt⟩

theorem right_inverse : Function.RightInverse (representative r) (index r) := by
  intro i
  have he : (labels r).get (first r i) = (distinct r).get i :=
    List.getElem_idxOf (first r i).isLt
  simp only [labels, List.get_eq_getElem, List.getElem_map, List.getElem_finRange] at he
  apply (List.nodup_dedup (labels r)).get_inj_iff.mp
  exact (get_index r _).trans he

variable {G : Type} [Group G] (ρ : RightAction G (Fin n)) (hi : ρ.Invariant r)

def act (a : Fin (count r)) (g : G) := index r (ρ.act (representative r a) g)

include hi in
theorem equivariant (x : Fin n) (g : G) : index r (ρ.act x g) = act r ρ (index r x) g :=
  (index_eq r _ _).mpr (hi ((index_eq r _ _).mp ((right_inverse r) _).symm) g)

def action : RightAction G (Fin (count r)) where
  act := act r ρ
  act_one a := by rw [act, ρ.act_one]; exact right_inverse r a
  act_mul a g h := by
    rw [act, ρ.act_mul, equivariant r ρ hi _ h]
    rfl

def layer : Layer ρ (action r ρ hi) where
  parent := index r
  covers := (right_inverse r).surjective
  respects := equivariant r ρ hi

theorem decrease {x y : Fin n} (hne : x ≠ y) (h : r x y) : count r < n := by
  simpa only [Fintype.card_fin] using Fintype.card_lt_of_surjective_not_injective
    (index r) (right_inverse r).surjective (fun hf => hne (hf ((index_eq r _ _).mpr h)))

theorem transitive (ht : ρ.Transitive) : (action r ρ hi).Transitive := by
  intro a b
  obtain ⟨g, hg⟩ := ht (representative r a) (representative r b)
  exact ⟨g, (congrArg (index r) hg).trans (right_inverse r b)⟩

end GI.Tables.BlockIndex
