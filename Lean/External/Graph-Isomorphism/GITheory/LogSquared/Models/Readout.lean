module

public import GITheory.LogSquared.Models.Volume

@[expose] public section

/-!
# Two deterministic table lookups and a full isomorphism test
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {U : Type} [Group U] [DecidableEq T] [DecidableEq U]

def read (R : List (T × U)) (x : T) : U :=
  ((R.find? (fun a => decide (a.1 = x))).map Prod.snd).getD 1

def back (R : List (T × U)) := read (R.map Prod.swap)

def test (u : List T) (v : List U) (R : List (T × U)) : Bool :=
  (u.all fun x => decide (back R (read R x) = x)) &&
  (v.all fun y => decide (read R (back R y) = y)) &&
  (u.all fun x => u.all fun y => decide (read R (x*y) = read R x * read R y))

theorem test_iff {u : List T} {v : List U} (hu : ∀ x, x ∈ u) (hv : ∀ y, y ∈ v)
    (R : List (T × U)) :
    test u v R = true ↔ ∃ e : T ≃* U, read R = ⇑e ∧ back R = ⇑e.symm := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,hu,hv,forall_const,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl,hr⟩,hm⟩
    exact ⟨⟨⟨read R, back R, hl, hr⟩, hm⟩, rfl, rfl⟩
  · rintro ⟨e,he,hb⟩
    simp [he,hb]

omit [Group T] [DecidableEq U] in
theorem read_graph (R : List (T × U)) (f : T → U)
    (h : ∀ x y, (x,y) ∈ R ↔ f x = y) : read R = f := by
  funext x
  unfold read
  cases he : R.find? (fun a => decide (a.1 = x)) with
  | none =>
    exact False.elim (List.find?_eq_none.mp he (x,f x) ((h _ _).mpr rfl) (by simp))
  | some a =>
    have hp := List.find?_some he
    have ha : a.1 = x := of_decide_eq_true hp
    exact ((h _ _).mp (List.mem_of_find?_eq_some he)).symm.trans (congrArg f ha)

theorem test_graph {u : List T} {v : List U} (hu : ∀ x, x ∈ u) (hv : ∀ y, y ∈ v)
    (R : List (T × U)) (e : T ≃* U) (h : ∀ x y, (x,y) ∈ R ↔ e x = y) :
    test u v R = true ∧ read R = ⇑e := by
  have hf := read_graph R e h
  refine ⟨(test_iff hu hv R).mpr ⟨e,hf,read_graph _ _ ?_⟩,hf⟩
  intro y x
  rw [List.mem_map, e.symm_apply_eq]
  constructor
  · rintro ⟨⟨a,b⟩,ha,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ((h _ _).mp ha).symm
  · intro he
    exact ⟨(x,y),(h _ _).mpr he.symm,rfl⟩

end GI.LogSquared.Models

