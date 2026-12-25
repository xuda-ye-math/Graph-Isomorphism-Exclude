module

public import GIE.Triples.Rank

@[expose] public section

/-! # Stable ordered names and a uniform polynomial round bound -/

noncomputable section
namespace GIE.Triples

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Saturation (index rank_lt rank_eq index_le transfer)

variable {n : ℕ} {A B : Cut n} {p : Maps n}

variable {c : Dye n} {x y : Site n}

theorem ordered (h : c x < c y) : step A c x < step A c y := by
  apply rank_lt.mpr
  let j : Fin (span n) := ⟨0,by unfold span; omega⟩
  exact ⟨j,fun i l => (Nat.not_lt_zero _ (show i.val < 0 from l)).elim,h⟩

theorem finer (h : step A c x = step A c y) : c x = c y :=
  le_antisymm (not_lt.mp fun u => (ordered u).ne h.symm) (not_lt.mp fun u => (ordered u).ne h)

def Ranked (c : Dye n) := ∀ w, index c w = c w

theorem ranked (A : Cut n) (j : ℕ) (c : Dye n) : Ranked (refineAt A j c) := by
  intro w
  unfold index refineAt
  exact congrArg amount (funext fun _ => propext rank_lt)

def load (c : Dye n) := amount (fun z : Site n × Site n => c z.1 = c z.2)

theorem split_or_done (q : Ranked c) (h : step A c ≠ c) : load (step A c) < load c := by
  have d : ∃ x y, c x = c y ∧ step A c x ≠ step A c y := by
    by_contra! e
    apply h
    funext x
    refine (ranked A 1 c x).symm.trans (Eq.trans ?_ (q x))
    apply congrArg amount
    funext z
    apply propext
    exact ⟨fun a => lt_of_not_ge fun w => w.eq_or_lt.elim
      (fun s => a.ne (e _ _ s).symm) (fun s => a.not_ge (ordered s).le),ordered⟩
  obtain ⟨x,y,e,l⟩ := d
  exact strict (fun _ w => finer w) (w := (x,y)) e l

theorem fixed (A : Cut n) : step A (stable A) = stable A := by
  let D := {c : Dye n // Ranked c}
  let init : D := ⟨start A,ranked _ _ _⟩
  let f (c : D) : D := ⟨step A c.val,ranked _ _ _⟩
  have drop (s : D) (h : f s ≠ s) : load (f s).val < load s.val :=
    split_or_done s.property (fun w => h (Subtype.ext w))
  have eq (i : ℕ) : (rounds f init i).val = series A i := by
    induction i with
    | zero => rfl
    | succ i h => exact congrArg (step A) h
  have stop : f (rounds f init (depth n)) = rounds f init (depth n) := by
    by_contra h
    have w := (descent f (fun v => load v.val) drop init (depth n)).resolve_left h
    have s := drop _ h
    have z : load init.val ≤ depth n := Finite.card_subtype_le _
    omega
  exact (congrArg (step A) (eq _).symm).trans
    ((congrArg Subtype.val stop).trans (eq _))

theorem series_bound (A : Cut n) (j : ℕ) (w : Site n) : series A j w < width n := by
  cases j <;> exact bound _ _ _ _

end GIE.Triples
