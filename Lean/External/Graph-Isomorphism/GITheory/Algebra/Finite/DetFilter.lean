module

public import GITheory.Algebra.Finite.DetAdditive
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# The determinant filtration by left ideals

At step `j` the test coefficient is `j+1`. We probe `y*x` for every `y`
in the ambient algebra. This convention makes stability under left
multiplication immediate. Additivity over the prime field suffices for
linearity in both arguments, and the ambient probes may be restricted to
a single fixed basis.
-/

noncomputable section

namespace GI.FiniteAlgebra.Radical

open Module Polynomial

variable {A K ι : Type*} [Ring A] [CommRing K] [Fintype ι] [DecidableEq ι]

structure Stage (ρ : A →+* Matrix ι ι K) (j : ℕ) where
  I : Ideal A
  mem : ∀ x : A, x ∈ I ↔ ∀ y : A, Agree (j+1) (D ρ (y*x)) 1

namespace Stage

variable {ρ : A →+* Matrix ι ι K} {j : ℕ}

def start (ρ : A →+* Matrix ι ι K) : Stage ρ 0 where
  I := ⊤
  mem x := by
    refine ⟨fun _ y i hi => ?_, fun _ => Submodule.mem_top⟩
    rw [show i = 0 by omega, D_const, AddMonoidAlgebra.coeff_one_zero]

theorem lower (s : Stage ρ j) (z : A) (hz : z ∈ s.I) : Agree (j+1) (D ρ z) 1 := by
  simpa only [one_mul] using (s.mem z).mp hz 1

theorem add_coeff (s : Stage ρ j) {x z : A} (hx : x ∈ s.I) (hz : z ∈ s.I) :
    (D ρ (x+z)).coeff (j+1) = (D ρ x).coeff (j+1) + (D ρ z).coeff (j+1) :=
  D_coeff_add ρ (Nat.succ_pos _) s.lower hx hz

def nextIdeal (s : Stage ρ j) : Ideal A where
  carrier := {x | x ∈ s.I ∧ ∀ y, (D ρ (y*x)).coeff (j+1) = 0}
  zero_mem' := ⟨s.I.zero_mem, by simp [D_zero, coeff_one]⟩
  add_mem' := by
    rintro x z ⟨hx, h⟩ ⟨hz, h'⟩
    refine ⟨s.I.add_mem hx hz, fun y => ?_⟩
    rw [mul_add, s.add_coeff (s.I.mul_mem_left y hx) (s.I.mul_mem_left y hz),
      h, h', add_zero]
  smul_mem' := by
    rintro a x ⟨hx, h⟩
    refine ⟨s.I.mul_mem_left a hx, fun y => ?_⟩
    change (D ρ (y * (a*x))).coeff (j+1) = 0
    rw [← mul_assoc, h]

def next (s : Stage ρ j) : Stage ρ (j+1) where
  I := s.nextIdeal
  mem x := by
    constructor
    · rintro ⟨hx, h⟩ y i hi
      by_cases he : i = j+1
      · rw [he, h, coeff_one, ite_eq_right (Nat.succ_ne_zero _)]
      · exact (s.mem x).mp hx y i (by omega)
    · intro h
      exact ⟨(s.mem x).mpr (fun y i hi => h y i (by omega)), fun y => by
        rw [h y (j+1) (by omega), coeff_one, ite_eq_right (Nat.succ_ne_zero _)]⟩

def run (ρ : A →+* Matrix ι ι K) : (j : ℕ) → Stage ρ j
  | 0 => start ρ
  | j+1 => (run ρ j).next

theorem next_mem (s : Stage ρ j) (x : A) :
    x ∈ s.next.I ↔ x ∈ s.I ∧ ∀ y, (D ρ (y*x)).coeff (j+1) = 0 := Iff.rfl

section Linear

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] {ρ : A →+* Matrix ι ι (ZMod p)}

def probe (s : Stage ρ j) (y : A) : (s.I.restrictScalars (ZMod p)) →ₗ[ZMod p] ZMod p :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun x => (D ρ (y*x.val)).coeff (j+1)
      map_zero' := by simp [D_zero, coeff_one]
      map_add' := by
        intro x z
        change (D ρ (y * (x.val + z.val))).coeff (j+1) = _
        rw [mul_add]
        exact s.add_coeff (s.I.mul_mem_left _ x.property) (s.I.mul_mem_left _ z.property) }

theorem probe_apply (s : Stage ρ j) (y x : A) (hx : x ∈ s.I) :
    s.probe y ⟨x,hx⟩ = (D ρ (y*x)).coeff (j+1) := rfl

def leftProbe (s : Stage ρ j) (x : A) (hx : x ∈ s.I) : A →ₗ[ZMod p] ZMod p :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun y => (D ρ (y*x)).coeff (j+1)
      map_zero' := by simp [D_zero, coeff_one]
      map_add' := by
        intro y z
        rw [add_mul]
        exact s.add_coeff (s.I.mul_mem_left _ hx) (s.I.mul_mem_left _ hx) }

theorem next_basis (s : Stage ρ j) {J : Type*} (b : Basis J (ZMod p) A) (x : A) :
    x ∈ s.next.I ↔ x ∈ s.I ∧ ∀ i, (D ρ (b i * x)).coeff (j+1) = 0 := by
  rw [s.next_mem]
  refine ⟨fun ⟨hx,h⟩ => ⟨hx,fun i => h (b i)⟩, ?_⟩
  rintro ⟨hx,h⟩
  have he : s.leftProbe x hx = 0 := b.ext h
  exact ⟨hx,fun y => LinearMap.congr_fun he y⟩

end Linear
end Stage
end GI.FiniteAlgebra.Radical
