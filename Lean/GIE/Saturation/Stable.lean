module

public import GIE.Saturation.Rank

@[expose] public section

/-! # Stabilization of the pair coloring augmented by singleton closures -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv

variable {n t : ℕ} {A B : Cut n} {x y z u v : Fin n} {p : Maps n}

variable {c : Palette n}

theorem positive : 9 ≤ span n := Nat.le_add_right ..

theorem ordered (h : c x y < c u v) : next A t c x y < next A t c u v := by
  apply rank_lt.mpr
  let j : Fin (span n) := ⟨0,lt_of_lt_of_le (by decide : 0 < 9) positive⟩
  exact ⟨j,fun i l => (Nat.not_lt_zero _ (show i.val < 0 from l)).elim,h⟩

theorem finer (h : next A t c x y = next A t c u v) : c x y = c u v :=
  le_antisymm (not_lt.mp fun u => (ordered u).ne h.symm) (not_lt.mp fun u => (ordered u).ne h)

def fixedRank (c : Palette n) := ∀ x y, index (Function.uncurry c) (x,y) = c x y

theorem ranked (A : Cut n) (t : ℕ) (c : Palette n) : fixedRank (next A t c) := by
  intro x y
  unfold index next
  congr 1
  exact funext fun z => propext rank_lt

def load (c : Palette n) :=
  amount (fun z : Sites n × Sites n => c z.1.1 z.1.2 = c z.2.1 z.2.2)

theorem split_or_done (q : fixedRank c) (h : next A t c ≠ c) : load (next A t c) < load c := by
  have d : ∃ x y u v, c x y = c u v ∧ next A t c x y ≠ next A t c u v := by
    by_contra! e
    apply h
    ext x y
    refine (ranked A t c x y).symm.trans (Eq.trans ?_ (q x y))
    apply congrArg amount
    funext z
    apply propext
    exact ⟨fun a => lt_of_not_ge fun w => w.eq_or_lt.elim
      (fun s => a.ne (e _ _ _ _ s).symm) (fun s => a.not_ge (ordered s).le),ordered⟩
  obtain ⟨x,y,u,v,e,l⟩ := d
  exact strict (fun _ w => finer w) (w := ((x,y),(u,v))) e l

def depth (n : ℕ) := Nat.card (Sites n × Sites n)

def series (A : Cut n) (t : ℕ) := rounds (next A t) (fun _ _ => 0)

def stable (A : Cut n) (t : ℕ) := series A t (depth n)

theorem exact (A : Cut n) (t : ℕ) : next A t (stable A t) = stable A t := by
  let D := {c : Palette n // fixedRank c}
  let init : D := ⟨fun _ _ => 0,fun x y => by simp [index,amount]⟩
  let f (c : D) : D := ⟨next A t c.val,ranked _ _ _⟩
  have drop (s : D) (h : f s ≠ s) : load (f s).val < load s.val :=
    split_or_done s.property (fun w => h (Subtype.ext w))
  have eq (i : ℕ) : (rounds f init i).val = series A t i := by
    induction i with
    | zero => rfl
    | succ i h => exact congrArg (next A t) h
  have stop : f (rounds f init (depth n)) = rounds f init (depth n) := by
    by_contra h
    have w := (descent f (fun v => load v.val) drop init (depth n)).resolve_left h
    have s := drop _ h
    have z : load init.val ≤ depth n := Finite.card_subtype_le _
    omega
  exact (congrArg (next A t) (eq _).symm).trans
    ((congrArg Subtype.val stop).trans (eq _))

theorem bound (A : Cut n) (t : ℕ) : bounded (stable A t) := by
  rw [← exact A t]
  exact next_bound _ _ _

end GIE.Saturation
