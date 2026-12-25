module

public import GITheory.Algebra.Finite.Solvable.Cyclic
public import GITheory.Algebra.Finite.Jacobson

@[expose] public section

/-!
# Proper invariant spaces from nonzero radical operators

A single nonvanishing image $xv$ generates a proper cyclic submodule.
Otherwise $v=yxv$ could hold for a radical operator $yx$, contradicting
invertibility of $1-yx$. This avoids computing the full radical image.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

theorem unit_injective {S : Subalgebra F (End F V)} {x : S} (h : IsUnit x) :
    Function.Injective x.val := by
  obtain ⟨u,rfl⟩ := h
  have he (v : V) : (↑u⁻¹ : S).val ((↑u : S).val v) = v :=
    congrArg (fun T : S => T.val v) (Units.inv_mul u)
  exact Function.LeftInverse.injective he

theorem cyclic_nonzero {v : V} (h : v ≠ 0) : (ρ.evaluate v).range ≠ ⊥ :=
  fun he => h (LinearMap.congr_fun (LinearMap.range_eq_bot.mp he) 1)

theorem cyclic_radical [IsArtinianRing ρ.operators] {x : ρ.operators}
    (hx : x ∈ Ring.jacobson ρ.operators) {v : V} (hv : x.val v ≠ 0) :
    (ρ.evaluate (x.val v)).range ≠ ⊤ := by
  intro h
  obtain ⟨y,hy⟩ := LinearMap.range_eq_top.mp h v
  have hh := Radical.nilpotent_of_mem_jacobson ((Ring.jacobson _).mul_mem_left y hx)
  have he : (1 - y*x : ρ.operators).val v = 0 := sub_eq_zero.mpr hy.symm
  have hz : v = 0 := unit_injective hh.isUnit_one_sub (he.trans (map_zero _).symm)
  exact hv (hz.symm ▸ map_zero x.val)

theorem nonunit_kernel {S : Subalgebra F (End F V)} [Finite S] {x : S} (h : ¬IsUnit x) :
    x.val.ker ≠ ⊥ := by
  intro he
  have hi := LinearMap.ker_eq_bot.mp he
  have ht : Function.Injective (fun y : S => x*y) := by
    intro y z hh
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact hi (congrArg (fun T : S => T.val v) hh)
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective ht 1
  exact h (IsUnit.of_mul_eq_one y hy)

theorem nonzero_kernel {S : Subalgebra F (End F V)} {x : S} (h : x ≠ 0) :
    x.val.ker ≠ ⊤ :=
  fun he => h (Subtype.ext (LinearMap.ker_eq_top.mp he))

end GI.FiniteAlgebra.LinearRight
