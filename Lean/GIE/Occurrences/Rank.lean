module

public import GIE.Closure.Count

@[expose] public section

/-! # Matching occurrences of a color in increasing index order -/

noncomputable section
namespace GIE.Occurrences

open GIE.Closure Equiv

variable {n m : ℕ} {X Y Z : Type} {f : Fin n → X} {g : Fin m → Y}

def multi (f : Fin n → X) (x : X) := amount (fun i => f i = x)
def rank (f : Fin n → X) (i : Fin n) := amount (fun j => f j = f i ∧ j < i)

theorem rank_lt (i : Fin n) : rank f i < multi f (f i) :=
  strict (P := fun j => f j = f i ∧ j < i) (Q := fun j => f j = f i)
    (fun _ e => e.1) (w := i) rfl (fun h => (lt_irrefl i) h.2)

theorem rank_strict {i j : Fin n} (h : f i = f j) (lt : i < j) : rank f i < rank f j :=
  strict (P := fun a => f a = f i ∧ a < i) (Q := fun a => f a = f j ∧ a < j)
    (fun _ p => ⟨p.1.trans h,lt_trans p.2 lt⟩) (w := i) ⟨h,lt⟩
    (fun p => (lt_irrefl _) p.2)

theorem unique {i j : Fin n} (h : f i = f j) (e : rank f i = rank f j) : i = j := by
  rcases lt_trichotomy i j with a|a|a
  · exact (ne_of_lt (rank_strict h a) e).elim
  · exact a
  exact (ne_of_lt (rank_strict h.symm a) e.symm).elim

def index (f : Fin n → X) (x : X) (i : {j // f j = x}) : Fin (multi f x) :=
  ⟨rank f i.val,lt_of_lt_of_eq (rank_lt _) (congrArg (multi f) i.property)⟩

theorem bijective (f : Fin n → X) (x : X) : Function.Bijective (index f x) := by
  have e : Nat.card {j // f j = x} = Nat.card (Fin (multi f x)) := by rw [Nat.card_fin]; rfl
  refine Function.Injective.bijective_of_nat_card_le ?_ e.ge
  exact fun i j p => Subtype.ext (unique (i.property.trans j.property.symm)
    (congrArg Fin.val p))

theorem exists_rank {x : X} {r : ℕ} (h : r < multi f x) :
    ∃ i, f i = x ∧ rank f i = r := by
  obtain ⟨i,e⟩ := (bijective f x).2 ⟨r,h⟩
  exact ⟨i.val,i.property,congrArg Fin.val e⟩

def Same (f : Fin n → X) (g : Fin m → Y) (e : Y ≃ X) :=
  ∀ y, multi f (e y) = multi g y

theorem Same.via {e : Y ≃ X} (p : Fin m ≃ Fin n) (h : ∀ i, f (p i) = e (g i)) :
    Same f g e := by
  intro y
  symm
  apply through p
  intro i
  rw [h,e.injective.eq_iff]

namespace Same

variable {e : Y ≃ X} (h : Same f g e)

include h in
theorem select (j : Fin m) : ∃ i, f i = e (g j) ∧ rank f i = rank g j :=
  exists_rank (by rw [h]; exact rank_lt j)

def pick (h : Same f g e) (j : Fin m) := Classical.choose (h.select j)

theorem chosen (j : Fin m) :
    f (h.pick j) = e (g j) ∧ rank f (h.pick j) = rank g j := Classical.choose_spec (h.select j)

def lift (h : Same f g e) : Fin m ≃ Fin n := Equiv.ofBijective h.pick (by
  constructor
  · intro i j r
    have a := (h.chosen i).1.symm.trans ((congrArg f r).trans (h.chosen j).1)
    exact unique (e.injective a)
      ((h.chosen i).2.symm.trans ((congrArg (rank f) r).trans (h.chosen j).2))
  · intro i
    obtain ⟨y,hy⟩ := e.surjective (f i)
    obtain ⟨j,p,b⟩ := exists_rank (f := g) (x := y) (r := rank f i)
      (by rw [← h,hy]; exact rank_lt _)
    exact ⟨j,unique ((h.chosen j).1.trans (by rw [p,hy])) ((h.chosen j).2.trans b)⟩)

theorem value (j : Fin m) : f (h.lift j) = e (g j) := (h.chosen j).1
theorem position (j : Fin m) : rank f (h.lift j) = rank g j := (h.chosen j).2

end Same

end GIE.Occurrences
