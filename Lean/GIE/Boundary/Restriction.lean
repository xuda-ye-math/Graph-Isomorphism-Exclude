module

public import GIE.Boundary.Frame

@[expose] public section

/-! # Restriction to ordered slots is functorial -/

noncomputable section
namespace GIE.Boundary

open GI GI.FiniteAlgebra.Transport GIE.Occurrences GIE.Pasting GIE.Closure Equiv

variable {n b : ℕ}

variable {A B C : Mark n} {p q : Maps n} {r s : Maps b}

def Fits (A B : Mark n) (p : Maps n) (i j : Fin b) :=
  (amount B ≤ i.val → j = i) ∧ ∀ x, slots b A (p x) j ↔ slots b B x i

theorem Fits.unique {i j k : Fin b} (a : Fits A B p i j) (d : Fits A B p i k) : j = k := by
  rcases le_or_gt (amount B) i.val with h|h
  · exact (a.1 h).trans (d.1 h).symm
  obtain ⟨x,g⟩ := (filled _).mpr h
  exact Fin.ext (((a.2 x).mpr g).2.symm.trans ((d.2 x).mpr g).2)

theorem exists_slot (h : MapsTo A B p) (ha : amount A ≤ b) (i : Fin b) :
    ∃ j, Fits A B p i j := by
  rcases le_or_gt (amount B) i.val with hi|hi
  · refine ⟨i,fun _ => rfl,fun x => iff_of_false ?_ ?_⟩
    · exact fun k => (not_lt.mpr (h.count.trans_le hi)) ((filled i).mp ⟨p x,k⟩)
    · exact fun k => (not_lt.mpr hi) ((filled i).mp ⟨x,k⟩)
  obtain ⟨x,u⟩ := (filled i).mpr hi
  have hx := (h x).mpr u.1
  refine ⟨⟨before A (p x),(before_lt hx).trans_le ha⟩,fun z => (hi.not_ge z).elim,fun y => ?_⟩
  constructor
  · intro e
    have a := p.injective (distinct e.1 hx e.2)
    exact a.symm ▸ u
  · intro e
    have a := distinct e.1 u.1 (e.2.trans u.2.symm)
    subst y
    exact ⟨hx,rfl⟩

theorem Fits.symm (_h : MapsTo A B p) {i j : Fin b} (a : Fits A B p i j) : Fits B A p⁻¹ j i := by
  constructor
  · intro u
    rcases le_or_gt (amount B) i.val with v|v
    · exact (a.1 v).symm
    obtain ⟨x,hx⟩ := (filled _).mpr v
    exact (u.not_gt ((filled _).mp ⟨p x,(a.2 x).mpr hx⟩)).elim
  · intro x
    simpa using (a.2 (p⁻¹ x)).symm

def choose (h : MapsTo A B p) (ha : amount A ≤ b) (i : Fin b) :=
  Classical.choose (exists_slot h ha i)

theorem chosen (h : MapsTo A B p) (ha : amount A ≤ b) (i : Fin b) :
    Fits A B p i (choose h ha i) := Classical.choose_spec (exists_slot h ha i)

theorem back (h : MapsTo A B p) (ha : amount A ≤ b) (hb : amount B ≤ b) (i : Fin b) :
    choose h.symm hb (choose h ha i) = i :=
  (chosen ..).unique ((chosen h ha i).symm h)

def restrict (h : MapsTo A B p) (ha : amount A ≤ b) : Maps b where
  toFun := choose h ha
  invFun := choose h.symm (h.count.symm.trans_le ha)
  left_inv := back h ha _
  right_inv := back h.symm _ ha

theorem restriction (h : MapsTo A B p) (ha : amount A ≤ b) :
    Shows A B p (restrict h ha) :=
  ⟨h,fun x i => (chosen h ha i).2 x,fun i => (chosen h ha i).1⟩

namespace Shows

theorem unique (h : Shows A B p r) (e : Shows A B p s) : r = s := by
  apply Equiv.ext
  intro i
  exact Fits.unique (p := p) (A := A) (B := B) (i := i)
    ⟨h.rest i,fun x => h.align x i⟩ ⟨e.rest i,fun x => e.align x i⟩

theorem mul (h : Shows A B p r) (e : Shows B C q s) : Shows A C (p*q) (r*s) where
  maps := h.maps.mul e.maps
  align x i := (h.align _ _).trans (e.align x i)
  rest i hi := by rw [Perm.mul_apply,e.rest i hi,h.rest i (e.maps.count.trans_le hi)]

theorem symm (a : Shows A B p r) : Shows B A p⁻¹ r⁻¹ where
  maps := a.maps.symm
  align x i := by simpa using (a.align (p⁻¹ x) (r⁻¹ i)).symm
  rest i hi := by
    apply r.injective
    rw [a.rest i (a.maps.count.symm.trans_le hi)]
    simp

theorem one (A : Mark n) : Shows A A 1 (1 : Maps b) :=
  ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => rfl⟩

end Shows

end GIE.Boundary
