module

public import GITheory.Group.Height.Outer.Geck.Positive.Diagram

@[expose] public section

/-!
# Diagram orbits as finite sets of roots

The orbit of a root is its cycle under the diagram permutation.
Finite sets give a common index for products and sums over each orbit.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι]

def orbit (D : Diagram b) (i : ι) : Finset ι :=
  (Set.toFinite {j | Equiv.Perm.SameCycle D.root i j}).toFinset

def Orb (D : Diagram b) := {O : Finset ι // ∃ i, O = orbit D i}

def orb (D : Diagram b) (i : ι) : Orb D := ⟨_, i, rfl⟩

variable {D : Diagram b}

def Orb.rep (O : Orb D) : ι := O.property.choose

theorem orb_rep (O : Orb D) : orb D O.rep = O :=
  Subtype.ext O.property.choose_spec.symm

theorem Orb.orbit_rep (O : Orb D) : orbit D O.rep = O.val :=
  O.property.choose_spec.symm

theorem orb_surjective (D : Diagram b) : Function.Surjective (orb D) :=
  fun O => ⟨O.rep, orb_rep O⟩

theorem orb_card_le (D : Diagram b) : Nat.card (Orb D) ≤ Nat.card ι :=
  Nat.card_le_card_of_surjective _ (orb_surjective D)

instance (D : Diagram b) : Finite (Orb D) :=
  Finite.of_surjective (orb D) (orb_surjective D)

theorem mem_orbit_cycle (D : Diagram b) (i j : ι) :
    j ∈ orbit D i ↔ Equiv.Perm.SameCycle D.root i j :=
  Set.Finite.mem_toFinset _

theorem mem_orbit_iff (D : Diagram b) (i j : ι) :
    j ∈ orbit D i ↔ ∃ n : ℕ, (D.root ^ n) i = j := by
  rw [mem_orbit_cycle]
  refine ⟨fun h => h.exists_nat_pow_eq, ?_⟩
  rintro ⟨n, rfl⟩
  exact (Equiv.Perm.SameCycle.refl _ _).pow_right

theorem mem_orbit (D : Diagram b) (i : ι) : i ∈ orbit D i :=
  (mem_orbit_cycle D i i).mpr (Equiv.Perm.SameCycle.refl _ _)

theorem Orb.rep_mem (O : Orb D) : O.rep ∈ O.val :=
  O.orbit_rep ▸ mem_orbit D O.rep

theorem orbit_eq_iff (D : Diagram b) (i j : ι) :
    orbit D j = orbit D i ↔ j ∈ orbit D i := by
  refine ⟨fun h => h ▸ mem_orbit D j, fun h => ?_⟩
  have h' := (mem_orbit_cycle D i j).mp h
  ext k
  rw [mem_orbit_cycle, mem_orbit_cycle]
  exact ⟨h'.trans, h'.symm.trans⟩

theorem orb_eq_iff (D : Diagram b) (i j : ι) :
    orb D j = orb D i ↔ j ∈ orbit D i :=
  Subtype.ext_iff.trans (orbit_eq_iff D i j)

theorem Orb.eq_iff (O : Orb D) (i : ι) : orb D i = O ↔ i ∈ O.val := by
  rw [← orb_rep O]
  exact orb_eq_iff D O.rep i

theorem Orb.mates (O : Orb D) {i j : ι} (hi : i ∈ O.val) (hj : j ∈ O.val) :
    j ∈ orbit D i :=
  (orb_eq_iff D i j).mp (((O.eq_iff j).mpr hj).trans ((O.eq_iff i).mpr hi).symm)

theorem Orb.pairing_zero [P.IsReduced] (O : Orb D) {e : ℕ} (h : TwistedType b e)
    {i j : ι} (hi : i ∈ O.val) (hj : j ∈ O.val) (hne : i ≠ j) : P.pairing i j = 0 := by
  obtain ⟨n, rfl⟩ := (mem_orbit_iff D i j).mp (O.mates hi hj)
  exact orbit_pairing h D i n hne.symm

end GI.Geck.Bruhat

end
