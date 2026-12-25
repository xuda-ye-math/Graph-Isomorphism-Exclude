module

public import GIE.Occurrences.Lifts
public import GIE.Closure.Refine
public import GIE.Machine.First
public import GITheory.Table.ColorSwaps

@[expose] public section

/-! # Generating the kernel by swaps in the small classes -/

noncomputable section
namespace GIE.Occurrences

open GIE.Closure Equiv

variable {n m : ℕ} {X Y Z : Type} {f : Fin n → X} {g : Fin m → Y}

open GI GI.Tables GIE.Machine
variable {t : ℕ} {g : Fin n → X}

theorem inhabited (f : Fin n → X) (t : ℕ) (i : Fin n) : ∃ j, twin f t i j :=
  ⟨i,rfl,rfl⟩

def color (f : Fin n → X) (t : ℕ) (i : Fin n) := (first (inhabited f t i)).val

theorem same_color {i j : Fin n} : color f t i = color f t j ↔ twin f t i j := by
  constructor
  · intro h
    have a := first_hit (inhabited f t i)
    have b := first_hit (inhabited f t j)
    rw [show first (inhabited f t i) = first (inhabited f t j) from Fin.ext h] at a
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  · intro h
    have e : twin f t i = twin f t j := by
      funext k
      simp only [twin,h.1,h.2]
    exact congrArg Fin.val (show first (inhabited f t i) = first (inhabited f t j) from
      (show ∀ (P Q : Fin n → Prop) (a : ∃ i, P i) (b : ∃ i, Q i),
        P = Q → first a = first b from by rintro P _ a b rfl; rfl) _ _ _ _ e)

def localSwaps (f : Fin n → X) (t : ℕ) := colorSwaps (color f t)

theorem kernel (p : Perm (Fin n)) :
    p ∈ listGroup (localSwaps f t) ↔ ∀ i, twin f t (p i) i := by
  rw [localSwaps,color_generators,color_iff]
  simp only [same_color]

theorem local_length (f : Fin n → X) (t : ℕ) : (localSwaps f t).length ≤ n*n :=
  (colorSwaps_length _).trans (sq _).le

theorem Same.label {e : Perm X} (a : Same f g e) (t : ℕ) (i : Fin n) :
    mark f t (a.lift i) = mark g t i := by
  rw [mark,mark,a.value,a,a.position]

/-- On large classes use the numbered lift. On small classes retain the given permutation. -/
theorem correct_small {e : Perm X} {w p : Perm (Fin n)}
    (a : ∀ i, f (w i) = e (g i)) (b : ∀ i, f (p i) = e (g i)) (t : ℕ) :
    ∃ k ∈ listGroup (localSwaps f t), ∀ i,
      split t (fun x y => f x = f y) ((k*w) i) (p i) := by
  let y := fun i => if multi f (f i) ≤ t then p (w⁻¹ i) else i
  have h (i) : f (y i) = f i := by
    unfold y
    split
    · rw [b,← a]
      simp
    · rfl
  have hi : Function.Injective y := by
    intro i j eq
    have l : f i = f j := (h i).symm.trans ((congrArg f eq).trans (h j))
    unfold y at eq
    rw [l] at eq
    split at eq
    · exact (w⁻¹).injective (p.injective eq)
    · exact eq
  let k : Perm (Fin n) := Equiv.ofBijective y (Finite.injective_iff_bijective.mp hi)
  refine ⟨k,(kernel k).mpr ?_,?_⟩
  · intro i
    apply twin_iff.mpr
    refine ⟨h i,?_⟩
    change multi f (f (y i)) ≤ t ∨ y i = i
    rw [h]
    exact or_iff_not_imp_left.mpr (fun z => ite_eq_right z)
  · intro i
    have r (x : Fin n) : amount (fun v => f x = f v) = multi f (f x) :=
      congrArg amount (funext fun z => propext eq_comm)
    rw [split,r]
    change f (y (w i)) = f (p i) ∧ (y (w i) = p i ∨ t < multi f (f (y (w i))))
    rw [h,a,b]
    exact ⟨rfl,or_iff_not_imp_right.mpr (fun z => by simp [y,a,le_of_not_gt z])⟩

end GIE.Occurrences
