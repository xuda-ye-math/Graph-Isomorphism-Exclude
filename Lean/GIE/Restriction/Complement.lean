module

public import GIE.Restriction.Family

@[expose] public section

/-! # Extending a bijection without supplied complement images -/

noncomputable section
namespace GIE.Restriction

open GI GI.FiniteAlgebra.Transport Equiv GIE.Closure GIE.Boundary
open scoped Classical

variable {n : ℕ} {A B : Mark n}

def outside (A : Mark n) : Mark n := fun x => ¬ A x

/-- On the complement use the order inherited from the ambient vertex set. -/
structure Ordered (A B : Mark n) (p : Maps n) : Prop where
  maps : MapsTo A B p
  rest : ∀ x, ¬ B x → before (outside A) (p x) = before (outside B) x

theorem of_generator (p : Perm (Subtype A)) : Ordered A A (Perm.ofSubtype p) := by
  constructor
  · intro x
    by_cases a : A x
    · rw [Perm.ofSubtype_apply_coe p ⟨x,a⟩]
      exact iff_of_true (p _).property a
    rw [Perm.ofSubtype_apply_of_not_mem _ a]
  · intro x h
    rw [Perm.ofSubtype_apply_of_not_mem _ h]

def ordering (A : Mark n) := Equiv.ofBijective (number A) (onto A)

namespace Completion

variable (e : Subtype B ≃ Subtype A)

include e in
theorem equal_size : amount (outside B) = amount (outside A) := by
  obtain ⟨p,m,_⟩ := Pieces.Cut.extend e
  exact through p (fun i => not_congr (m i).symm)

def tail : Subtype (outside B) ≃ Subtype (outside A) :=
  ((ordering (outside B)).trans (finCongr (equal_size e))).trans (ordering (outside A)).symm

def total : Maps n := Equiv.subtypeCongr e (tail e)

theorem seed (x : Subtype B) : total e x = (e x).val := by
  simp [total,Equiv.subtypeCongr,x.property]
  rfl

theorem off {x : Fin n} (a : ¬ B x) : total e x = (tail e ⟨x,a⟩).val := by
  simp [total,Equiv.subtypeCongr,a]
  rfl

theorem ordered : Ordered A B (total e) := by
  constructor
  · intro x
    by_cases h : B x
    · rw [seed e ⟨x,h⟩]
      exact iff_of_true (e _).property h
    rw [off e h]
    exact iff_of_false (tail e ⟨x,h⟩).property h
  · intro x h
    rw [off e h]
    exact congrArg Fin.val ((ordering (outside A)).apply_symm_apply
      (finCongr (equal_size e) (ordering (outside B) ⟨x,h⟩)))

end Completion

/-- The compact table has one entry per seed and no unused tail. -/
def small {p : Maps n} (h : Ordered A B p) : Maps (amount A) :=
  restrict h.maps le_rfl

def entry (A B : Mark n) (v : Maps (amount A)) (x y : Fin n) :=
  (∃ i, slots (amount A) B x i ∧ slots (amount A) A y (v i)) ∨
    (¬ B x ∧ ¬ A y ∧ before (outside A) y = before (outside B) x)

theorem entry_iff {p : Maps n} (h : Ordered A B p) (x y : Fin n) :
    entry A B (small h) x y ↔ p x = y := by
  have r : Shows A B p (small h) := restriction h.maps le_rfl
  constructor
  · rintro (⟨i,u,v⟩|⟨nx,ny,e⟩)
    · have a := (r.align x i).mpr u
      exact distinct a.1 v.1 (a.2.trans v.2.symm)
    exact distinct (A := outside A) (mt (h.maps x).mp nx) ny ((h.rest x nx).trans e.symm)
  · rintro rfl
    by_cases hx : B x
    · let i : Fin (amount A) := ⟨before B x,(before_lt hx).trans_le h.maps.count.ge⟩
      exact .inl ⟨i,⟨hx,rfl⟩,(r.align x i).mpr ⟨hx,rfl⟩⟩
    exact .inr ⟨hx,mt (h.maps x).mp hx,h.rest x hx⟩

end GIE.Restriction
