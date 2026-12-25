module

public import GITheory.Group.Cover
public import GIModel.Program

@[expose] public section

/-!
# Colored, weighted rows on one boundary

Both the representative and the transport permutation store inverse maps.
Thus a labeling x has wire set Θ x, and a point map with wire value f
takes it to Θ (x f). Subgroups always act on the labels.
-/

namespace GIE.Labels

open GI

abbrev Map (b : ℕ) := Equiv.Perm (Fin b)

structure Row (b : ℕ) where
  color : Bits
  generators : List (Map b)
  rep : Map b
  weight : ℕ

abbrev Key (b : ℕ) := Bits × Set (Map b)

variable {b : ℕ}

def Row.key (r : Row b) : Key b :=
  (r.color, RightSet (listGroup r.generators) r.rep)

def move (q : Key b) (f : Map b) : Key b :=
  (q.1, {u | u * f⁻¹ ∈ q.2})

@[simp] theorem move_one (q : Key b) : move q 1 = q := by
  ext u <;> simp [move]

theorem move_mul (q : Key b) (f g : Map b) :
    move q (f * g) = move (move q f) g := by
  ext u <;> simp [move, mul_assoc]

@[simp] theorem move_cancel (q : Key b) (f : Map b) :
    move (move q f) f⁻¹ = q := by rw [← move_mul, mul_inv_cancel, move_one]

theorem move_eq_iff (q r : Key b) (f : Map b) :
    move q f = r ↔ q = move r f⁻¹ := by
  constructor
  · rintro rfl
    exact (move_cancel _ _).symm
  · rintro rfl
    rw [← move_mul, inv_mul_cancel, move_one]

theorem move_key (r : Row b) (f : Map b) :
    move r.key f = (r.color, RightSet (listGroup r.generators) (r.rep * f)) := by
  apply Prod.ext rfl
  ext g
  change g * f⁻¹ * r.rep⁻¹ ∈ listGroup r.generators ↔
    g * (r.rep * f)⁻¹ ∈ listGroup r.generators
  rw [mul_inv_rev, mul_assoc]

theorem wire_action (x f : Map b) (i : Fin b) :
    (x * f)⁻¹ i = f⁻¹ (x⁻¹ i) := by
  rw [mul_inv_rev]
  rfl

/-- The two inclusions compare actual subgroups even for redundant generator lists. -/
theorem key_test (x y : Row b) (f : Map b) :
    move x.key f = y.key ↔ x.color = y.color ∧
      listGroup x.generators ≤ listGroup y.generators ∧
      listGroup y.generators ≤ listGroup x.generators ∧
      x.rep * f * y.rep⁻¹ ∈ listGroup x.generators := by
  rw [move_key, Row.key, Prod.mk.injEq, eq_comm (a := RightSet _ _),
    rightSet_eq_iff, mem_rightSet]
  constructor
  · rintro ⟨hc, he, hm⟩
    exact ⟨hc, he.ge, he.le, he ▸ hm⟩
  · rintro ⟨hc, hl, hr, hm⟩
    exact ⟨hc, le_antisymm hr hl, hl hm⟩

end GIE.Labels
