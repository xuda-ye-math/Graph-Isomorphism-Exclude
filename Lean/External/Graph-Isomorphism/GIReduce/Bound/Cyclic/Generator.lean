module

public import GITheory.Bound.Cyclic.Affine
public import GIReduce.Bound.Small.Listing

@[expose] public section

/-!
# Listing only the small visible cyclic subgroup

The quotient by j-th powers may itself be large. Membership and
equality there are computed on lifts by sifting. The orbit is computed
only in the cyclic image of order at most j. Scanning the resulting
list for a generator supplies a second anchor for the affine action.
-/

namespace GI.Faithful

namespace CyclicGenerator

open GI.Sift GI.Tables.Fixed

variable {A : Type} [Group A] [Finite A] [DecidableEq A]
    (l : List A) (n : ℕ) (hl : listGroup l = ⊤) (hn : Nat.card A ≤ n)

include hl hn in
theorem complete (x : A) : x ∈ Numbering.elements l n := by
  have h := reached_complete (Numbering.regular A) 1 l id
    (fun g _ => ⟨_,rfl⟩) n hn (show x ∈ listGroup l from hl.symm ▸ Subgroup.mem_top _)
  obtain ⟨r,hr,he⟩ := (mem_reached _ _ _).mp h
  have he' : r = x := by simpa [Numbering.regular] using he
  exact he' ▸ hr

def test (x : A) := l.all fun y => (List.range n).any fun i => x^i == y

def pick := (l.find? (test l n)).getD 1

omit [Finite A] in
theorem test_iff (x : A) :
    test l n x ↔ ∀ y ∈ l, ∃ i < n, x ^ i = y := by
  simp only [test,List.all_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq]

omit [Finite A] in
theorem pick_spec [IsCyclic A] (covers : ∀ y, y ∈ l) (hn : Nat.card A ≤ n) :
    ∀ y, ∃ i : ℕ, pick l n ^ i = y := by
  let _ := Fintype.ofList l covers
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := A)
  have ht : test l n x := by
    rw [test_iff]
    intro y _
    have he := IsCyclic.image_range_card hx
    have hm := Finset.mem_univ y
    rw [← he] at hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨i,(Finset.mem_range.mp hi).trans_le hn,rfl⟩
  unfold pick
  cases h : l.find? (test l n) with
  | none => exact False.elim ((List.find?_eq_none.mp h) x (covers x) ht)
  | some a =>
    intro y
    obtain ⟨i,_,hi⟩ := (test_iff _ _ _).mp (List.find?_some h) y (covers y)
    exact ⟨i,hi⟩

end CyclicGenerator

namespace TopBase

open GI.Tables.Fixed

variable {d : ℕ} (J : TopBase d) (j : ℕ)

abbrev eqVisible : DecidableEq (J.visible j) :=
  letI : DecidableEq (J.powerCover j).denote := (J.level j).eqDenote
  inferInstance

def visibleList : List (J.visible j) :=
  letI := J.eqVisible j
  Numbering.elements (J.localGens j) j

theorem visible_complete (hj : 0 < j) (x : J.visible j) : x ∈ J.visibleList j := by
  let _ := J.eqVisible j
  exact CyclicGenerator.complete _ _ (J.localGens_exact j) (J.visible_order j hj) x

theorem visible_length (hj : 0 < j) : (J.visibleList j).length ≤ j := by
  let _ := J.eqVisible j
  have he := Numbering.distinct (J.localGens j) j
  let _ := Fintype.ofList (J.visibleList j) (J.visible_complete j hj)
  exact (List.Nodup.length_le_card he).trans ((Nat.card_eq_fintype_card.symm).le.trans
    (J.visible_order j hj))

abbrev visibleEnum (hj : 0 < j) : Fintype (J.visible j) :=
  letI := J.eqVisible j
  Fintype.ofList _ (J.visible_complete j hj)

def distinguished : J.visible j :=
  letI := J.eqVisible j
  CyclicGenerator.pick (J.visibleList j) j

theorem distinguished_spec (hj : 0 < j) : ∀ y, ∃ n : ℕ, J.distinguished j ^ n = y := by
  let _ := J.eqVisible j
  exact CyclicGenerator.pick_spec _ j (J.visible_complete j hj) (J.visible_order j hj)

end TopBase
end GI.Faithful
