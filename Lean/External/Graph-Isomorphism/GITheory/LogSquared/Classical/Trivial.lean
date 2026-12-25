module

public import GITheory.LogSquared.Classical.Restrict

@[expose] public section

/-!
# Triviality on a column radical detects a trivial full action

A signed swap gives the opposite root groups. The elementary
commutator identity then gives the remaining roots. No simplicity
assumption or lower bound on the field size is needed.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Multiplicative LinearRoot

variable {F ι V K : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Field K] [AddCommGroup V] [Module K V]

local notation "u" => SpecialLinearGroup.transvection

theorem column (i : Unit ⊕ ι) (hi : i ≠ first ι) (a : F) :
    ∃ v : ι → F, radical (ofAdd v) = u hi a := by
  cases i with
  | inl x => cases x; exact (hi rfl).elim
  | inr i =>
    refine ⟨Pi.single i a,?_⟩
    change block (Pi.single i a) 1 = _
    apply SpecialLinearGroup.ext
    intro j k
    cases j <;> cases k <;>
      simp [block,SpecialLinearGroup.transvection_coe,Matrix.single_apply,
        Matrix.one_apply,Pi.single_apply,first,eq_comm]

theorem opposite {i j : ι} (h : i ≠ j) (a : F) :
    swapRoot h 1 * u h (-a) = u h.symm a * swapRoot h 1 := by
  apply eq_of_apply
  intro v l
  by_cases hi : l = i
  · subst l
    simp [mul_smul,swap_apply,root_apply,h,h.symm]
  by_cases hj : l = j
  · subst l
    simp [mul_smul,swap_apply,root_apply,h.symm]
    ring
  simp [mul_smul,swap_apply,root_apply,hi,hj]

def Pair.Active (P : Pair ι F K V) : Prop :=
  ∃ (v : ι → F) (x : V), act P.translation v x ≠ x

theorem inactive [Nonempty ι] (ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V))
    (h : ¬ (Pair.ofFull ρ).Active) (g : SpecialLinearGroup (Unit ⊕ ι) F) : ρ g = 1 := by
  have hc (i : Unit ⊕ ι) (hi : i ≠ first ι) (a : F) : ρ (u hi a) = 1 := by
    obtain ⟨v,hv⟩ := column i hi a
    rw [← hv]
    exact LinearEquiv.ext fun x => by_contra fun hn => h ⟨v,x,hn⟩
  have hr (j : Unit ⊕ ι) (hj : first ι ≠ j) (a : F) : ρ (u hj a) = 1 := by
    have e := congrArg ρ (opposite hj.symm a)
    rw [map_mul,map_mul,hc,mul_one] at e
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)
  apply MonoidHom.mem_ker.mp
  apply generate ρ.ker _ g
  intro i j hij a
  apply MonoidHom.mem_ker.mpr
  by_cases hi : i = first ι
  · subst i; exact hr j hij a
  by_cases hj : first ι = j
  · subst j; exact hc i hij a
  have e := congrArg ρ (elementary_relation hi hj hij a (1 : F))
  simpa only [map_mul,hc,hr,mul_one] using e.symm

end GI.LogSquared.Classical.Natural
