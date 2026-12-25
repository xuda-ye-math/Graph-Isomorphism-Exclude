module

public import GITheory.Group.Height.Outer.Ree.Kernel.Cubes
public import GITheory.Group.Height.Outer.Ree.Kernel.Series

@[expose] public section

/-!
# Derived length of the action on the upper unipotent subgroup

The ordered pair consists of the full upper unipotent subgroup and
the split torus. Its fourth derived subgroup fixes the upper subgroup
pointwise. This holds in every finite field with the Ree twist.
-/

namespace GI.Height.OuterBudget.SmallRee

open GI.Ree GI.Height.OuterBudget.Opposite

variable {F : Type*} [Field F] [CharP F 3] [Finite F] {π : F ≃+* F}

theorem kernel (hπ : Twist π) (a : pair (U hπ) (H π))
    (ha : a ∈ Subgroup.derivedSeries (pair (U hπ) (H π)) 4) :
    ∀ x ∈ U hπ, a.val x = x := by
  have := H_cyclic π
  exact three_layer_kernel (Z_le_V hπ) (V_le_U hπ) (commutator_U_V hπ).le
    (fun _ hx => (mem_Z_iff_commute hπ (V_le_U hπ hx)).mpr)
    (cubes hπ) (center_orbit hπ) (cube_cosets hπ) a ha

theorem action_derived (hπ : Twist π) :
    Subgroup.derivedSeries (restrict (pair (U hπ) (H π)) (U hπ)
      (fun a => ((mem_pair _ _ _).mp a.property).1)).range 4 = ⊥ := by
  let p := restrict (pair (U hπ) (H π)) (U hπ)
    (fun a => ((mem_pair _ _ _).mp a.property).1)
  rw [← Subgroup.map_derivedSeries_eq p.rangeRestrict_surjective,Subgroup.map_eq_bot_iff]
  intro a ha
  exact MonoidHom.mem_ker.mpr
    (Subtype.ext (MulEquiv.ext fun x => Subtype.ext (kernel hπ a ha x.val x.property)))

theorem action_solvable (hπ : Twist π) :
    Group.IsSolvable (restrict (pair (U hπ) (H π)) (U hπ)
      (fun a => ((mem_pair _ _ _).mp a.property).1)).range :=
  ⟨4,action_derived hπ⟩

end GI.Height.OuterBudget.SmallRee
