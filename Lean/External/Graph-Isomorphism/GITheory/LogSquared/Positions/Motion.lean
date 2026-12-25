module

public import GITheory.LogSquared.Positions.NormalDichotomy

@[expose] public section

/-!
# Movement of a commutator is at most twice the movement of its first entry
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open scoped commutatorElement

def fixedSpace (g : J) : Submodule E V := LinearMap.ker (g.val.toLinearMap - LinearMap.id)

theorem fixedSpace_iff (g : J) (v : V) : v ∈ fixedSpace g ↔ g.val v = v :=
  sub_eq_zero

theorem fixed_bracket (g y : J) :
    fixedSpace g ⊓ (fixedSpace g).map y.val.toLinearMap ≤ fixedSpace ⁅g,y⁆ := by
  rintro _ ⟨hg,w,hw,rfl⟩
  have he := (fixedSpace_iff g w).mp hw
  have he' : g.val (y.val w) = y.val w := (fixedSpace_iff g _).mp hg
  rw [fixedSpace_iff,commutatorElement_def]
  change g.val (y.val (g.val.symm (y.val.symm (y.val w)))) = y.val w
  rw [y.val.symm_apply_apply,g.val.symm_apply_eq.mpr he.symm,he']

theorem twice [FiniteDimensional E V] (g y : J) :
    2 * finrank E (fixedSpace g) ≤ finrank E V + finrank E (fixedSpace ⁅g,y⁆) := by
  have he := (fixedSpace g).finrank_sup_add_finrank_inf_eq
    ((fixedSpace g).map y.val.toLinearMap)
  rw [← (y.val.submoduleMap (fixedSpace g)).finrank_eq,← two_mul] at he
  rw [← he]
  exact Nat.add_le_add (Submodule.finrank_le _) (Submodule.finrank_mono (fixed_bracket g y))

variable {p : J →* T} (c : Critical p)
include c

theorem Critical.central_fixed {g : J} (hg : g ∈ Subgroup.center J) (hne : g ≠ 1) :
    fixedSpace g = ⊥ := by
  have he : ∀ a : J, ∀ x ∈ fixedSpace g, a.val x ∈ fixedSpace g := by
    intro a x hx
    rw [fixedSpace_iff]
    change (g*a).val x = a.val x
    rw [← Subgroup.mem_center_iff.mp hg a]
    exact congrArg a.val ((fixedSpace_iff _ _).mp hx)
  apply (c.primitive.1.invariant _ he).resolve_right
  intro ht
  apply hne
  exact Subtype.ext (LinearEquiv.ext fun x => (fixedSpace_iff _ x).mp (ht.symm.le (Submodule.mem_top)))

end Test

end GI.LogSquared.Positions
end

