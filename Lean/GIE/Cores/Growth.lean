module

public import GIE.Saturation.Compute

@[expose] public section

/-! # Remember the last small core, then perform exactly one final expansion -/

noncomputable section
namespace GIE.Cores

open GI GIE.Pieces GIE.Boundary GIE.Closure GIE.Saturation Equiv

variable {n b t : ℕ} {A B : Piece n} {x y : Fin n} {p : Maps n}

abbrev State (A : Piece n) := {D : Mark n // A.mark ≤ D ∧ D ≤ A.inside}

def beginAt (A : Piece n) : State A := ⟨A.mark,le_rfl,A.sub⟩

def cut (D : State A) : Cut n := ⟨A,D.val,D.property.1,D.property.2⟩

def link (A : Piece n) (x y : Fin n) := A.inside x ∧ A.inside y ∧ A.graph.Adj x y

def seeds (t : ℕ) (D : State A) : Mark n := fun x => D.val x ∨ selected (cut D) t x

def close (t : ℕ) (D : State A) : Mark n := cl A.inside (link A) t (seeds t D)

def expand (t : ℕ) (D : State A) : State A :=
  ⟨fun x => A.inside x ∧ close t D x,
    fun x h => ⟨A.sub x h,seed x (.inl (D.property.1 x h))⟩,fun _ v => v.1⟩

def advance (b t : ℕ) (D : State A) :=
  if amount (expand t D).val ≤ b then expand t D else D

def prior (A : Piece n) (b t : ℕ) := rounds (advance b t) (beginAt A) n

def core (A : Piece n) (b t : ℕ) : Cut n := cut (expand t (prior A b t))

theorem old (t : ℕ) (D : State A) : D.val ≤ (expand t D).val :=
  fun x h => ⟨D.property.2 x h,seed x (.inl h)⟩

theorem extra (t : ℕ) (D : State A) :
    selected (cut D) t ≤ (expand t D).val :=
  fun x h => ⟨h.1.1.1,seed x (.inr h)⟩

theorem grows (b t : ℕ) (D : State A) : D.val ≤ (advance b t D).val := by
  unfold advance
  split
  · exact old t D
  · exact le_rfl

theorem small_prior (h : amount A.mark ≤ b) : amount (prior A b t).val ≤ b := by
  suffices ∀ j, amount (rounds (advance b t) (beginAt A) j).val ≤ b from this n
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [rounds,advance]
    split
    · assumption
    · exact ih

theorem last (A : Piece n) (b t : ℕ) : advance b t (prior A b t) = prior A b t := by
  let size (D : State A) := n - amount D.val
  have d (D : State A) (h : advance b t D ≠ D) : size (advance b t D) < size D := by
    obtain ⟨x,u,v⟩ : ∃ x, (advance b t D).val x ∧ ¬ D.val x := by
      by_contra! e
      exact h (Subtype.ext (le_antisymm e (grows b t D)))
    have g := strict (grows b t D) u v
    have m : amount (advance b t D).val ≤ n :=
      (Finite.card_subtype_le _).trans_eq (Nat.card_fin _)
    unfold size
    omega
  by_contra e
  have a := (descent (advance b t) size d (beginAt A) n).resolve_left e
  have v := d _ e
  change size (prior A b t) + n ≤ _ at a
  have z : size (beginAt A) ≤ n := Nat.sub_le ..
  omega

theorem froze (s : amount (core A b t).core ≤ b) :
    expand t (prior A b t) = prior A b t := by
  simpa only [advance,ite_eq_left (show amount (expand t (prior A b t)).val ≤ b from s)]
    using last A b t

theorem empty (s : amount (core A b t).core ≤ b) :
    ¬ ∃ x, good (core A b t) t (stable (core A b t) t) x := by
  intro r
  obtain ⟨x,h⟩ := pick_exists r
  have h : selected (core A b t) t x := h
  rw [core,froze s] at h
  have v := extra t _ x h
  rw [froze s] at v
  exact h.1.1.2 v

theorem full (A : Piece n) (b : ℕ) (h : n ≤ t) : (core A b t).core = A.inside := by
  ext x
  exact ⟨And.left,fun v => ⟨v,all_points ((Nat.card_fin _).trans_le h) _⟩⟩

end GIE.Cores
