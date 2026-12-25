module

public import GITheory.Group.Height.Proper.Size

@[expose] public section

/-!
# A variable coefficient in the first-stage bound

A linear estimate for the outer mass with any uniform coefficient
suffices. The resulting potential loss is the reciprocal of twice the
row coefficient. The sharper constant for a square automorphism bound
remains available independently.
-/

namespace GI.Height.Proper.Row

open Subgroup

variable {P I T H : Type} [Group P] [Finite P] [Group T] [Finite T]
    [Finite I] [IsSimpleGroup T] [Group.IsPerfect T] {A F : Subgroup P} [F.Normal]
    {j C c : ℕ} {p : I → F →* T} (r : Row p)

include r

theorem mass_scaled (hc : centralizer (F : Set P) = ⊥)
    (ho : mass (Simple.Outer T) ≤ c * mass T) :
    mass P ≤ (129+c) * mass F := by
  have hm := Nat.mul_le_mul_left (Nat.card I) ho
  rw [mul_left_comm,← r.mass_power] at hm
  rw [add_mul]
  exact (r.mass_outer hc).trans (Nat.add_le_add_left hm _)

variable [Group H] [Finite H]

theorem proper_scaled (h : A ⊔ F = ⊤) (ha : A ≠ ⊤) (hnt : Nontrivial A)
    (small : Cheap T) (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i))
    (hC : 0 < C) (hsize : mass P ≤ C * mass F) (hj : j+1 ≤ height H)
    (hm : mass P ≤ mass H) :
    potential A ≤ potential H - 1 / (2 * (C : ℝ)) := by
  rcases r.dichotomy h ha small hu ht with hh|⟨hh,hs⟩
  · have hp := potential.unit hnt (show height A < height H by omega)
      ((mass.mono A).trans hm)
    have he : 1 / (2 * (C : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
      linarith
    exact hp.trans (sub_le_sub_left he _)
  have hs' := Nat.mul_le_mul_left C hs
  have hm' : (2*C+1)*mass A ≤ (2*C)*mass H := by
    have ha' := (mass.mono A).trans hsize
    have hh' := Nat.mul_le_mul_left C hm
    rw [mul_add,mul_left_comm C 2,mul_left_comm C 2] at hs'
    rw [add_mul,one_mul,mul_assoc,mul_assoc]
    omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    potential.ratio hnt (hh.trans hj) (a := 2*C) (by omega) hm'

end GI.Height.Proper.Row
