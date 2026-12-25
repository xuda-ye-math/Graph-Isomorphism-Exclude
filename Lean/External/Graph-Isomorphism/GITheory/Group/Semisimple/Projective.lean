module

public import GITheory.Group.Semisimple.Scalars
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

@[expose] public section

/-!
# Rank-one root elements of projective special linear groups

A single off-diagonal transvection survives the central quotient
injectively. Diagonal matrices with reciprocal entries induce all
square scalars on that root group, in every dimension at least two.
-/

namespace GI

open Matrix

namespace LinearRoot

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
variable {i j : ι} (hij : i ≠ j)

local notation "u" => SpecialLinearGroup.transvection hij (F := F)

theorem add (x y : F) : u (x + y) = u x * u y :=
  Subtype.ext (transvection_mul_transvection_same i j hij x y).symm

theorem survives (x : F) (hx : u x ∈ Subgroup.center (SpecialLinearGroup ι F)) :
    x = 0 := by
  have he := SpecialLinearGroup.scalar_eq_self_of_mem_center hx i
  have hc := congrArg (fun m : Matrix ι ι F => m i j) he
  simpa [scalar_apply,diagonal_apply_ne _ hij, SpecialLinearGroup.transvection_coe,
    one_apply_ne hij] using hc.symm

open SpecialLinearGroup

theorem diag_action (c : Fˣ) (x : F) :
    diag2n hij (c : F) c.ne_zero * u x = u ((c : F)^2 * x) * diag2n hij (c : F) c.ne_zero := by
  apply SpecialLinearGroup.ext
  intro k l
  rw [coe_mul,coe_mul,diag2n_coe,transvection_coe,transvection_coe,
    mul_add,add_mul,mul_one,one_mul,Matrix.add_apply,Matrix.add_apply]
  congr 1
  rw [diagonal_mul,mul_diagonal]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l
      simp [Ne.symm hij,pow_two,mul_assoc,mul_comm]
    · simp [Ne.symm hl]
  · simp [Ne.symm hk]

theorem torus (c : Fˣ) : ∃ t : SpecialLinearGroup ι F,
    ∀ x : F, t * u x = u ((c : F)^2 * x) * t :=
  ⟨diag2n hij (c : F) c.ne_zero, diag_action hij c⟩

theorem image {T : Type*} [Group T] (p : SpecialLinearGroup ι F →* T)
    (hp : ∀ x, p (u x) = 1 → x = 0) : PowerScalars T F 2 := by
  refine ⟨fun x => p (u x), ?_, fun x y => by simp only [add,map_mul], fun c => ?_⟩
  · intro x y he
    have hneg : p (u (-y)) * p (u y) = 1 := by
      rw [← map_mul, ← add,neg_add_cancel, SpecialLinearGroup.transvection_coeff_zero,map_one]
    apply sub_eq_zero.mp
    apply hp
    rw [sub_eq_add_neg,add_comm,add,map_mul,show p (u x) = p (u y) from he,hneg]
  · obtain ⟨t,ht⟩ := torus hij c
    exact ⟨p t,fun x => by rw [← map_mul, ← map_mul,ht]⟩

end LinearRoot

theorem PowerScalars.projective (ι F : Type*) [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [Field F] : PowerScalars (ProjectiveSpecialLinearGroup ι F) F 2 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  exact LinearRoot.image hij (QuotientGroup.mk' _) fun x hx =>
    LinearRoot.survives hij x ((QuotientGroup.eq_one_iff _).mp hx)

theorem EmbedsSym.projective_field_size {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [Field F] [Finite F] {d : ℕ}
    (h : EmbedsSym d (ProjectiveSpecialLinearGroup ι F)) : Nat.card F ≤ 2*d :=
  h.field_size (PowerScalars.projective ι F) (by decide)

end GI
