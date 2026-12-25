module

public import GITheory.LogSquared.Dense.Dual
public import GITheory.Group.Height.Outer.Order.Count

@[expose] public section

/-!
# Orbit labels for linear isometries

Only the second argument of the pairing needs to be linear. In
particular, its first argument may use a field involution.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Module GI.Simple.OuterOrder
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V)

structure Pairing where
  map : V → Dual F V
  injective : Function.Injective map
  invariant : ∀ (g : G) (x y : V), map (ρ g x) (ρ g y) = map x y

def Fixes (S : Subgroup G) (U : Submodule F V) : Prop :=
  ∀ g ∈ S, ∀ x ∈ U, ρ g x = x

def point (x : V) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    change ρ (g*h) x = x
    rw [map_mul,mul_apply_eq_comp,show ρ h x = x from hh]
    exact hg
  inv_mem' := fun {g} hg => by
    change ρ g⁻¹ x = x
    apply (ρ g).injective
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    exact (show ρ g x = x from hg).symm

variable {ρ} (P : Pairing ρ) {S : Subgroup G} {U : Submodule F V}

include P in
theorem orbit [Finite F] [FiniteDimensional F V] (hs : Fixes ρ S U) (x : V) :
    (point ρ x).relIndex S ≤ Nat.card F^(finrank F V - finrank F U) := by
  have : Finite (Dual F V) := Module.finite_of_finite F
  have hh (g : S) : P.map (ρ g.val x) - P.map x ∈ U.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    have h := P.invariant g.val x y
    rw [hs _ g.property _ hy] at h
    exact sub_eq_zero.mpr h
  let f : S → U.dualAnnihilator := fun g => ⟨_,hh g⟩
  have hi : ∀ a b, f a = f b → a⁻¹ * b ∈ (point ρ x).subgroupOf S := by
    intro a b he
    have he' : P.map (ρ a.val x) - P.map x = P.map (ρ b.val x) - P.map x :=
      congrArg Subtype.val he
    have hx := P.injective (sub_left_injective he')
    change ρ (a.val⁻¹ * b.val) x = x
    rw [map_mul,mul_apply_eq_comp,← hx,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
    rfl
  have hb := index_labels _ f hi
  rw [Dense.linear_size F] at hb
  have hu := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rwa [show finrank F V - finrank F U = finrank F U.dualAnnihilator by omega]

end GI.LogSquared.Polar
