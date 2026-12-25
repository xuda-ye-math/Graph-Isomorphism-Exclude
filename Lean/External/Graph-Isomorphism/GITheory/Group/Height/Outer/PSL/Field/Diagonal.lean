module

public import GITheory.Group.Height.Outer.PSL.Field.Semilinear
public import GITheory.Group.Height.Outer.PSL2.Field

@[expose] public section

/-!
# The diagonal and field parts of the root stabilizer

The scalar on a root is the ratio of two vertex weights. This gives an
explicit diagonal description, and the kernel of the field action commutes.
-/

noncomputable section

namespace GI.Height.OuterBudget.Projective

variable {n : ℕ} {F : Type*} [Field F] [Finite F] {i j : Fin (n+3)}

theorem opposite (e : stabilizer n F) (hij : i ≠ j) :
    coord e hij 1 * coord e hij.symm 1 = 1 := by
  obtain ⟨k,hik,hjk⟩ := spare i j
  apply mul_right_cancel₀ (coord_one_ne e hik)
  rw [mul_assoc,← scale_product e hij.symm hik hjk,← scale_product e hij hjk hik,one_mul]

def weights (e : stabilizer n F) (i : Fin (n+3)) : Fˣ :=
  if h : i = 0 then 1 else Units.mk0 (coord e h 1) (coord_one_ne e h)

theorem weight_ratio (e : stabilizer n F) (hij : i ≠ j) :
    coord e hij 1 = (weights e i : F) / (weights e j : F) := by
  by_cases hj : j = 0
  · subst j
    simp [weights,hij]
  apply (eq_div_iff (weights e j).ne_zero).mpr
  by_cases hi : i = 0
  · subst i
    simpa [weights,hj] using opposite e hij
  simpa [weights,hi,hj] using (scale_product e hij hj hi).symm

theorem diagonal_field (e : stabilizer n F) (hij : i ≠ j) (x : F) :
    coord e hij x = normalized e x * (weights e i : F) / (weights e j : F) := by
  rw [coord_normalized e hij x,weight_ratio,← mul_div_assoc]

theorem scalar_kernel {e : stabilizer n F} (h : e ∈ (fieldMap n F).ker)
    (hij : i ≠ j) (x : F) : coord e hij x = x * coord e hij 1 := by
  have he : normalized e = 1 := MonoidHom.mem_ker.mp h
  rw [coord_normalized e hij x,he,RingAut.one_apply]

theorem kernel_commute {e f : stabilizer n F} (he : e ∈ (fieldMap n F).ker)
    (hf : f ∈ (fieldMap n F).ker) : e * f = f * e := by
  apply coord_ext
  intro i j hij x
  rw [coord_mul,coord_mul,scalar_kernel he hij (coord f hij x),
    scalar_kernel hf hij (coord e hij x),scalar_kernel hf hij x,scalar_kernel he hij x]
  ring

theorem stabilizer_derived (n : ℕ) (F : Type*) [Field F] [Finite F] :
    Subgroup.derivedSeries (stabilizer n F) 2 = ⊥ := by
  have h : Subgroup.derivedSeries (stabilizer n F) 1 ≤ (fieldMap n F).ker := by
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro e _ f _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact RankTwo.field_commute _ _
  rw [Subgroup.derivedSeries_succ,Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro e he
  exact Subgroup.mem_centralizer_iff.mpr fun _ hf => kernel_commute (h hf) (h he)

end GI.Height.OuterBudget.Projective
