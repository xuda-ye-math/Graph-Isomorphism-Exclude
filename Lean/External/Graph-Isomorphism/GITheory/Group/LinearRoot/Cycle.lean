module

public import GITheory.Group.LinearRoot.Elements
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Propagating elementary matrices around a cycle

A permutation of the coordinates can be realized up to diagonal
scalars in the special linear group. Conjugating by its realization
propagates one complete root group. With one full cycle this gives
all adjacent pairs and then all ordered pairs by commutators.
-/

namespace GI.LinearRoot

open Matrix Matrix.SpecialLinearGroup

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable {i j k : ι}

local notation "u" => SpecialLinearGroup.transvection

def Realizes (g : SpecialLinearGroup ι F) (p : Equiv.Perm ι) : Prop :=
  ∃ d : ι → F, (∀ i, d i ≠ 0) ∧ ∀ v : ι → F, ∀ i, (g • v) (p i) = d i * v i

theorem realize (F : Type*) [Field F] [Nonempty ι] (p : Equiv.Perm ι) :
    ∃ g : SpecialLinearGroup ι F, Realizes g p := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let P : Matrix ι ι F := Matrix.permMatrixHom p
  have hi : P.det ≠ 0 := by
    apply det_ne_zero_of_right_inverse (B := Matrix.permMatrixHom p⁻¹)
    unfold P
    rw [← map_mul,mul_inv_cancel,map_one]
  let d (j : ι) := if j = i then P.det⁻¹ else 1
  have hd : (P * Matrix.diagonal d).det = 1 := by
    rw [det_mul,det_diagonal]
    simp [d,hi]
  refine ⟨⟨_,hd⟩,d,fun j => ?_, fun v j => ?_⟩
  · by_cases h : j = i <;> simp [d,h,hi]
  · change ((Equiv.Perm.permMatrix F p⁻¹ * Matrix.diagonal d) *ᵥ v) (p j) = d j * v j
    rw [← mulVec_mulVec,permMatrix_mulVec,Function.comp_apply]
    change (Matrix.diagonal d *ᵥ v) (p.symm (p j)) = _
    rw [p.symm_apply_apply,mulVec_diagonal]

theorem Realizes.root {g : SpecialLinearGroup ι F} {p : Equiv.Perm ι} (hg : Realizes g p)
    (hij : i ≠ j) (b : F) : ∃ a : F,
      g * u hij a = u (p.injective.ne hij) b * g := by
  obtain ⟨d,hd,he⟩ := hg
  refine ⟨b * d j / d i,?_⟩
  apply eq_of_apply
  intro v l
  obtain ⟨k,rfl⟩ := p.surjective l
  rw [mul_smul,mul_smul,he,root_apply,root_apply,he,he]
  by_cases hk : k = i
  · subst k
    simp
    field_simp [hd i]
  · simp [hk]

def Full (H : Subgroup (SpecialLinearGroup ι F)) (i j : ι) : Prop :=
  ∀ hij : i ≠ j, ∀ a : F, u hij a ∈ H

namespace Full

variable {H : Subgroup (SpecialLinearGroup ι F)}

theorem refl (i : ι) : Full H i i := fun hi => (hi rfl).elim

theorem trans (h : Full H i j) (h' : Full H j k) : Full H i k := by
  by_cases hij : i = j
  · exact hij.symm ▸ h'
  by_cases hjk : j = k
  · exact hjk ▸ h
  intro hik a
  have he := elementary_relation hij hjk hik a (1 : F)
  rw [mul_one] at he
  apply (H.mul_mem_cancel_right (H.mul_mem (h' hjk 1) (h hij a))).mp
  rw [← he]
  exact H.mul_mem (h hij a) (h' hjk 1)

theorem move {g : SpecialLinearGroup ι F} {p : Equiv.Perm ι} (h : Full H i j)
    (hg : Realizes g p) (hm : g ∈ H) : Full H (p i) (p j) := by
  intro hp b
  have hij : i ≠ j := fun he => hp (congrArg p he)
  obtain ⟨a,ha⟩ := hg.root hij b
  exact (H.mul_mem_cancel_right hm).mp (ha ▸ H.mul_mem hm (h hij a))

theorem cycle {g : SpecialLinearGroup ι F} {p : Equiv.Perm ι}
    (h : Full H i (p i)) (hg : Realizes g p) (hm : g ∈ H)
    (hc : p.IsCycle) (hs : ∀ j, p j ≠ j) (j k : ι) : Full H j k := by
  have edge (a : ι) : Full H a (p a) := by
    obtain ⟨n,h1,h2,rfl⟩ := (hc.sameCycle (hs i) (hs a)).exists_pow_eq p
    clear h1 h2
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.move hg hm
  obtain ⟨n,h1,h2,rfl⟩ := (hc.sameCycle (hs j) (hs k)).exists_pow_eq p
  clear h1 h2
  induction n with
  | zero => simpa using (refl (H := H) j)
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (edge _)

end Full

theorem rotate_ne {n : ℕ} (i : Fin (n+2)) : finRotate (n+2) i ≠ i :=
  Equiv.Perm.mem_support.mp (by rw [support_finRotate]; exact Finset.mem_univ _)

end GI.LinearRoot
