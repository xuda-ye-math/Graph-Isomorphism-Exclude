module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Commute
public import GITheory.Group.Height.Outer.Geck.Weyl.FixedGroup

@[expose] public section

/-!
# Fixed simple-orbit elements

Each sign defines an additive one-parameter family. The twist rotates
its factors and carries the last coefficient back to the first one
by the defining property of the orbit field.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Fintype ι] [P.IsReduced] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (σ : RingAut K) (i : b.support) (s : Bool)

theorem simpleOrbit_zero : simpleOrbit D σ i s 0 = 1 := by
  unfold simpleOrbit orbitProduct
  refine List.prod_eq_one ?_
  intro x hx
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
  rw [Subfield.coe_zero,map_zero,simpleElement_zero]

include h

theorem simpleOrbit_add (a c : orbitField D σ i) :
    simpleOrbit D σ i s (a+c) = simpleOrbit D σ i s a * simpleOrbit D σ i s c := by
  simp only [simpleOrbit,Subfield.coe_add,map_add,simpleElement_add]
  exact orbitProduct.mul _ _ _ (fun _ _ hm hn =>
    orbit_simple_commute D i h hm hn s s _ _)

theorem simpleOrbit_neg (a : orbitField D σ i) :
    simpleOrbit D σ i s (-a) = (simpleOrbit D σ i s a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← simpleOrbit_add h,neg_add_cancel,simpleOrbit_zero]

variable [Finite K]

theorem simpleOrbit_fixed (a : orbitField D σ i) :
    simpleOrbit D σ i s a ∈ fixedGroup D σ := by
  rw [mem_fixedGroup_iff D σ (simpleOrbit_mem D σ i s a)]
  let f (n : ℕ) := simpleElement ((D.base ^ n) i) s ((σ ^ n) a.val)
  refine orbitProduct.fixed (orbit D i.val).card f (group b K)
    (fun _ => simpleElement_mem _ _ _) (D.twist σ) ?_ ?_ ?_
  · intro n
    unfold f
    rw [twist_simpleElement,pow_succ',pow_succ',Equiv.Perm.mul_apply,RingAut.mul_apply]
  · unfold f
    rw [orbit_base_card,(mem_orbitField D σ i _).mp a.property,pow_zero,pow_zero]
    rfl
  exact fun n hm hn => orbit_simple_commute D i h hm hn s s _ _

end GI.Geck.Bruhat

end
