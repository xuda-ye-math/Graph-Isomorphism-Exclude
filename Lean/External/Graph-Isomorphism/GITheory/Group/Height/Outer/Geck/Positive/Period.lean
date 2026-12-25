module

public import GITheory.Group.Height.Outer.Geck.Positive.Orbits

@[expose] public section

/-!
# Periods and ordered products on a diagram orbit

The cardinality of an orbit is the least positive returning exponent.
The first full period enumerates its elements without repetition and
provides the order for multiplying the associated Weyl reflections.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] (D : Diagram b) (i : ι)

theorem orbit_card_pos : 0 < (orbit D i).card :=
  Finset.Nonempty.card_pos ⟨i, mem_orbit D i⟩

theorem orbit_pow_mem (n : ℕ) : (D.root ^ n) i ∈ orbit D i :=
  (mem_orbit_iff D i _).mpr ⟨n, rfl⟩

theorem orbit_pow_eq_pow_iff (m n : ℕ) :
    (D.root ^ m) i = (D.root ^ n) i ↔ m % (orbit D i).card = n % (orbit D i).card := by
  classical
  let _ := Fintype.ofFinite ι
  by_cases hi : D.root i = i
  · have he : orbit D i = {i} := by
      ext j
      rw [mem_orbit_cycle, Finset.mem_singleton]
      exact ⟨fun h => (h.eq_of_left hi).symm, by rintro rfl; exact Equiv.Perm.SameCycle.refl _ _⟩
    simp [he, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hi, Nat.mod_one]
  · have he : orbit D i = (Equiv.Perm.cycleOf D.root i).support := by
      ext j
      rw [mem_orbit_cycle, Equiv.Perm.mem_support_cycleOf_iff' hi]
    rw [he]
    have h := Equiv.Perm.zpow_eq_zpow_on_iff D.root (m := (m : ℤ)) (n := (n : ℤ)) hi
    rw [zpow_natCast, zpow_natCast] at h
    exact_mod_cast h

theorem orbit_pow_eq_iff (n : ℕ) : (D.root ^ n) i = i ↔ (orbit D i).card ∣ n := by
  simpa [Nat.dvd_iff_mod_eq_zero] using orbit_pow_eq_pow_iff D i n 0

theorem orbit_pow_card : (D.root ^ (orbit D i).card) i = i :=
  (orbit_pow_eq_iff D i _).mpr dvd_rfl

theorem orbit_pow_inj {m n : ℕ} (hm : m < (orbit D i).card) (hn : n < (orbit D i).card) :
    (D.root ^ m) i = (D.root ^ n) i ↔ m = n := by
  rw [orbit_pow_eq_pow_iff, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

theorem orbit_pow_mod (n : ℕ) : (D.root ^ (n % (orbit D i).card)) i = (D.root ^ n) i := by
  rw [orbit_pow_eq_pow_iff, Nat.mod_mod]

def orbitList : List ι :=
  (List.range (orbit D i).card).map fun n => (D.root ^ n) i

theorem orbitList_nodup : (orbitList D i).Nodup :=
  List.nodup_range.map_on fun _ hm _ hn =>
    (orbit_pow_inj D i (List.mem_range.mp hm) (List.mem_range.mp hn)).mp

theorem mem_orbitList (j : ι) : j ∈ orbitList D i ↔ j ∈ orbit D i := by
  rw [orbitList, List.mem_map, mem_orbit_iff]
  refine ⟨fun ⟨n, _, hn⟩ => ⟨n, hn⟩, ?_⟩
  rintro ⟨n, rfl⟩
  exact ⟨_, List.mem_range.mpr (Nat.mod_lt n (orbit_card_pos D i)), orbit_pow_mod D i n⟩

def orbitReflection : P.weylGroup :=
  ((orbitList D i).map (weylGroup.ofIdx P)).prod

theorem orbitReflection_eq_range :
    orbitReflection D i = ((List.range (orbit D i).card).map
      (fun n => weylGroup.ofIdx P ((D.root ^ n) i))).prod := by
  rw [orbitReflection, orbitList, List.map_map]
  rfl

def folded : Subgroup P.weylGroup :=
  Subgroup.closure (Set.range fun k : b.support => orbitReflection D k)

theorem orbitReflection_mem (k : b.support) : orbitReflection D k ∈ folded D :=
  Subgroup.subset_closure ⟨k, rfl⟩

end GI.Geck.Bruhat

end
