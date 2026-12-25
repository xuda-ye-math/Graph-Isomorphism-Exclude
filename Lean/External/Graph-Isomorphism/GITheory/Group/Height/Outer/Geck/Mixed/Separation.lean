module

public import GITheory.Group.Height.Outer.Geck.Mixed.Minors
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Separating two roots by two simple coroots

Raising one group element to opposite entries of the first row
kills that row. The value on the second row is a power indexed by
the minor, so a suitable element of order greater than four suffices.
-/

namespace GI.Geck.Bruhat

open RootPairing Mixed

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  (P : RootPairing ι ℤ M N) (b : P.Base)

theorem separation_of_minor {G : Type*} [Group G] (t : G) (i j : ι)
    (h : ¬ (orderOf t : ℤ) ∣ 4 - P.coxeterWeight i j) :
    ∃ k l : b.support,
      (t ^ (-P.pairing i l)) ^ P.pairing i k * (t ^ P.pairing i k) ^ P.pairing i l = 1 ∧
      (t ^ (-P.pairing i l)) ^ P.pairing j k * (t ^ P.pairing i k) ^ P.pairing j l ≠ 1 := by
  have hm := mt (minor_dvd b i j) h
  push Not at hm
  obtain ⟨k,l,hkl⟩ := hm
  refine ⟨k,l,?_,?_⟩
  · rw [← zpow_mul,← zpow_mul,← zpow_add]
    convert zpow_zero t using 2
    ring
  · rw [← zpow_mul,← zpow_mul,← zpow_add,ne_eq,← orderOf_dvd_iff_zpow_eq_one]
    convert hkl using 2
    ring

variable [Finite ι] [P.IsReduced]

theorem separation_of_order {G : Type*} [Group G] (t : G) (ht : 4 < orderOf t)
    (i j : ι) (hij : i ≠ j) (hn : P.root i ≠ -P.root j) :
    ∃ k l : b.support, ∃ a c : G, a ^ P.pairing i k * c ^ P.pairing i l = 1 ∧
      a ^ P.pairing j k * c ^ P.pairing j l ≠ 1 := by
  have h : ¬ (orderOf t : ℤ) ∣ 4 - P.coxeterWeight i j := by
    intro hd
    obtain ⟨hl,hu⟩ := minor_bounds i j hij hn
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hd)
    omega
  obtain ⟨k,l,he⟩ := separation_of_minor P b t i j h
  exact ⟨k,l,t ^ (-P.pairing i l),t ^ P.pairing i k,he⟩

variable (K : Type*) [Field K] [Finite K]

theorem separation_small (hq : 5 < Nat.card K) (i j : ι) (hij : i ≠ j)
    (hn : P.root i ≠ -P.root j) :
    ∃ k l : b.support, ∃ a c : Kˣ, a ^ P.pairing i k * c ^ P.pairing i l = 1 ∧
      a ^ P.pairing j k * c ^ P.pairing j l ≠ 1 := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  exact separation_of_order P b t (by rw [ht,Nat.card_units]; omega) i j hij hn

theorem separation (hq : 32 < Nat.card K) (i j : ι) (hij : i ≠ j)
    (hn : P.root i ≠ -P.root j) :
    ∃ k l : b.support, ∃ a c : Kˣ, a ^ P.pairing i k * c ^ P.pairing i l = 1 ∧
      a ^ P.pairing j k * c ^ P.pairing j l ≠ 1 :=
  separation_small P b K (by omega) i j hij hn

end GI.Geck.Bruhat
