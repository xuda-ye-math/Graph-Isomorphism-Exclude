module

public import GIE.Closure.Iteration

@[expose] public section

/-! # One refinement round and a simultaneous small-class split -/

noncomputable section
namespace GIE.Closure

open Equiv

variable {V W C D : Type}

/-- Matching a neighborhood uses the same permutation for the old classes and the arc tags. -/
def balanced (L : V → V → D) (P : Relation V) (x y : V) : Prop :=
  ∃ e : Perm V, ∀ z, P z (e z) ∧ L x z = L y (e z)

def refine (L : V → V → D) (P : Relation V) : Relation V :=
  fun x y => P x y ∧ balanced L P x y

def split (t : ℕ) (P : Relation V) : Relation V :=
  fun x y => P x y ∧ (x = y ∨ t < amount (P x))

def step (L : V → V → D) (t : ℕ) (P : Relation V) := split t (refine L P)

def point (P : Relation V) (x : V) := ∀ y, P x y → x = y

def start (c : V → C) (A : V → Prop) : Relation V :=
  fun x y => c x = c y ∧ (x = y ∨ ¬A x ∧ ¬A y)

variable {P Q : Relation V} {c : V → C} {A B : V → Prop} {L : V → V → D} {t u : ℕ}

theorem block_eq (h : Equivalence P) {x y} (e : P x y) : P x = P y := by
  funext z
  exact propext ⟨h.trans (h.symm e),h.trans e⟩

theorem same (h : Equivalence P) {x y} : P x = P y ↔ P x y :=
  ⟨fun e => by rw [e]; exact h.refl _,block_eq h⟩

theorem start_equiv (c : V → C) (A : V → Prop) : Equivalence (start c A) := by
  constructor
  · intro x
    exact ⟨rfl,Or.inl rfl⟩
  · rintro x y ⟨h,rfl | h'⟩
    · exact ⟨rfl,Or.inl rfl⟩
    exact ⟨h.symm,.inr h'.symm⟩
  · rintro x y z ⟨a,rfl | h⟩ ⟨b,k⟩
    · exact ⟨b,k⟩
    rcases k with rfl | k
    · exact ⟨a,.inr h⟩
    exact ⟨a.trans b,.inr ⟨h.1,k.2⟩⟩

theorem refine_equiv (L : V → V → D) (h : Equivalence P) : Equivalence (refine L P) := by
  constructor
  · exact fun x => ⟨h.refl x,1,fun z => ⟨h.refl z,rfl⟩⟩
  · rintro x y ⟨a,e,b⟩
    refine ⟨h.symm a,e.symm,fun z => ?_⟩
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [e.symm_apply_apply]
    exact ⟨h.symm (b w).1,(b w).2.symm⟩
  · rintro x y z ⟨a,e,b⟩ ⟨d,f,g⟩
    exact ⟨h.trans a d,e.trans f,fun v =>
      ⟨h.trans (b v).1 (g (e v)).1,(b v).2.trans (g (e v)).2⟩⟩

theorem split_equiv (t : ℕ) (h : Equivalence P) : Equivalence (split t P) := by
  constructor
  · exact fun x => ⟨h.refl _,Or.inl rfl⟩
  · rintro x y ⟨a,b⟩
    exact ⟨h.symm a,b.imp Eq.symm (fun k => by rwa [← block_eq h a])⟩
  · rintro x y z ⟨a,rfl | b⟩ ⟨d,k⟩
    · exact ⟨d,k⟩
    exact ⟨h.trans a d,.inr b⟩

theorem step_le (L : V → V → D) (t : ℕ) (P : Relation V) : step L t P ≤ P :=
  fun _ _ h => h.1.1

theorem refine_mono (L : V → V → D) (h : P ≤ Q) : refine L P ≤ refine L Q := by
  rintro x y ⟨a,e,b⟩
  exact ⟨h _ _ a,e,fun z => ⟨h _ _ (b z).1,(b z).2⟩⟩

theorem split_mono [Finite V] (hu : u ≤ t) (h : P ≤ Q) : split t P ≤ split u Q :=
  fun x _ a => ⟨h _ _ a.1,a.2.imp_right fun k => lt_of_le_of_lt hu
    (lt_of_lt_of_le k (subset (h x)))⟩

end GIE.Closure
