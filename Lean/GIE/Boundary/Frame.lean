module

public import GIE.Pasting.Incidence
public import GIE.Occurrences.Rank

@[expose] public section

/-! # Canonical slots and the fixed unused tail -/

noncomputable section
namespace GIE.Boundary

open GI GI.FiniteAlgebra.Transport GIE.Occurrences GIE.Pasting GIE.Closure Equiv

variable {n b : ℕ}

abbrev Mark (n : ℕ) := Fin n → Prop

def before (A : Mark n) (x : Fin n) := amount (fun y => A y ∧ y < x)

variable {A B C : Mark n} {x y : Fin n}

theorem before_lt (hx : A x) : before A x < amount A :=
  strict (P := fun z => A z ∧ z < x) (fun _ h => h.1) hx (fun h => (lt_irrefl _) h.2)

theorem increasing (h : x < y) (ha : A x) : before A x < before A y :=
  strict (P := fun z => A z ∧ z < x) (Q := fun z => A z ∧ z < y)
    (fun _ u => ⟨u.1,lt_trans u.2 h⟩) ⟨ha,h⟩ (fun u => (lt_irrefl _) u.2)

theorem distinct (a : A x) (c : A y) (h : before A x = before A y) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · exact (ne_of_lt (increasing e a) h).elim
  · exact e
  exact (ne_of_lt (increasing e c) h.symm).elim

def number (A : Mark n) (x : {i // A i}) : Fin (amount A) := ⟨before A x.val,before_lt x.property⟩

theorem onto (A : Mark n) : Function.Bijective (number A) :=
  Function.Injective.bijective_of_nat_card_le
    (fun i j e => Subtype.ext (distinct i.property j.property (congrArg Fin.val e)))
    (by rw [Nat.card_fin]; exact le_rfl)

theorem locate {k : ℕ} (a : k < amount A) : ∃ x, A x ∧ before A x = k := by
  obtain ⟨i,e⟩ := (onto A).2 ⟨k,a⟩
  exact ⟨i.val,i.property,congrArg Fin.val e⟩

def slots (b : ℕ) (A : Mark n) : Frame n b := fun x i => A x ∧ before A x = i.val

theorem filled (i : Fin b) : (∃ x, slots b A x i) ↔ i.val < amount A :=
  ⟨fun ⟨_,p,e⟩ => e ▸ before_lt p,locate⟩

def MapsTo (A B : Mark n) (p : Maps n) := ∀ x, A (p x) ↔ B x

variable {p q : Maps n}

theorem MapsTo.symm (h : MapsTo A B p) : MapsTo B A p⁻¹ := by
  intro x
  simpa using (h (p⁻¹ x)).symm

theorem MapsTo.mul (h : MapsTo A B p) (e : MapsTo B C q) : MapsTo A C (p*q) :=
  fun _ => (h _).trans (e _)

theorem MapsTo.count (h : MapsTo A B p) : amount A = amount B :=
  (through p fun x => (h x).symm).symm

def Fixed (B : Mark n) (v : Maps b) := ∀ i : Fin b, amount B ≤ i.val → v i = i

structure Shows (A B : Mark n) (p : Maps n) (v : Maps b) : Prop where
  maps : MapsTo A B p
  align : Align (slots b A) (slots b B) p v
  rest : Fixed B v

end GIE.Boundary
