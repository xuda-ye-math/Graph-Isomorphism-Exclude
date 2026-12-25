module

public import GITheory.Vector.Weights.Target

@[expose] public section

/-!
# Weight of the remaining positions

Each distinct integral width receives an extra fourth-power reserve.
There are at most t positive widths. This permits exact widths in the
algorithm, without rounding the local exponents to powers of two.
-/

namespace GI.Selection

open Primitive

variable {X : Type} [Fintype X] (w : X → ℕ) (s : Scales) {a t : ℕ}

def omegaSum := ∑ x, height (w x)
def kinds : Finset ℕ := Finset.univ.image w
def mass := omegaSum w + (kinds w).card * s.r^4
def same (a : ℕ) := Finset.univ.filter fun x => w x = a

theorem same_iff (x : X) : x ∈ same w a ↔ w x = a := by simp [same]

theorem kinds_iff : a ∈ kinds w ↔ ∃ x, w x = a := by simp [kinds]

theorem omega_lower : Fintype.card X ≤ omegaSum w := by
  rw [omegaSum,← Finset.card_univ]
  have h : (∑ _ : X, (1 : ℕ)) ≤ ∑ x, height (w x) := Finset.sum_le_sum fun x _ => height_pos _
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using h

theorem kinds_le (hp : ∀ x, 0 < w x) (ht : ∀ x, w x ≤ t) : (kinds w).card ≤ t := by
  have h : kinds w ⊆ Finset.Icc 1 t := by
    intro a ha
    obtain ⟨x,rfl⟩ := (kinds_iff _).mp ha
    exact Finset.mem_Icc.mpr ⟨hp x,ht x⟩
  simpa using Finset.card_le_card h

def kindFactor := 100000 * sixth

theorem mass_le (hd : 2 ≤ s.d) (hp : ∀ x, 0 < w x) (ht : ∀ x, w x ≤ 100000*s.r^2) :
    mass w s ≤ omegaSum w + kindFactor*s.d := by
  apply Nat.add_le_add_left
  refine (Nat.mul_le_mul_right _ (kinds_le w hp ht)).trans ?_
  rw [mul_assoc,← pow_add,kindFactor,mul_assoc]
  exact Nat.mul_le_mul_left 100000 (s.r_pow_le hd 6)

variable (K : Finset X)

omit [Fintype X] in
theorem omega_kept : omegaSum (fun x : K => w x.val) = ∑ x ∈ K, height (w x) := by
  rw [omegaSum,Finset.univ_eq_attach]
  exact Finset.sum_attach K (fun x => height (w x))

theorem kinds_kept : kinds (fun x : K => w x.val) ⊆ kinds w := by
  intro a ha
  obtain ⟨x,rfl⟩ := (kinds_iff _).mp ha
  exact (kinds_iff _).mpr ⟨x.val,rfl⟩

theorem kinds_lost (ha : (same w a).Nonempty) (hk : Disjoint K (same w a)) :
    (kinds (fun x : K => w x.val)).card < (kinds w).card := by
  obtain ⟨x,hx⟩ := ha
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (kinds_kept w K)).mpr
    ⟨a,(kinds_iff w).mpr ⟨x,(same_iff w _).mp hx⟩,?_⟩
  intro h
  obtain ⟨z,hz⟩ := (kinds_iff _).mp h
  exact Finset.disjoint_left.mp hk z.property ((same_iff _ _).mpr hz)

end GI.Selection
