module

public import GITheory.Group.Ree.Action.Coordinates.Factors
public import GITheory.Group.Ree.Action.Coordinates.Subgroup
public import GITheory.Group.Ree.Action.Weights.Weyl

@[expose] public section

/-!
# Generation by the unipotent subgroup, split torus and Weyl element

Each generator used in the matrix definition occurs in one of these
three sets. Thus the restrictions to them determine any automorphism.
-/

namespace GI.Ree

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem U_H_weyl_generate (hπ : Twist π) {K : Subgroup (group π)}
    (hu : U hπ ≤ K) (hh : H π ≤ K) (hw : weyl π ∈ K) : K = ⊤ := by
  apply top_unique
  intro g _
  refine Subgroup.closure_induction (p := fun x hx => (⟨x,hx⟩ : group π) ∈ K)
    ?_ K.one_mem (fun _ _ _ _ ha hb => K.mul_mem ha hb) (fun _ _ ha => K.inv_mem ha) g.property
  rintro _ (⟨x,rfl⟩|⟨y,rfl⟩|⟨z,rfl⟩|⟨t,rfl⟩|rfl)
  · exact hu ((mem_U hπ _).mpr ⟨x,0,0,Subtype.ext (shift_alpha_val π x)⟩)
  · exact hu ((mem_U hπ _).mpr ⟨0,y,0,Subtype.ext (shift_beta_val π y)⟩)
  · exact hu ((mem_U hπ _).mpr ⟨0,0,z,shift_root π z⟩)
  · exact hh (diagonal_mem_H π t)
  · exact hw

theorem generation (hπ : Twist π) (a : MulAut (group π))
    (hu : ∀ x ∈ U hπ, a x = x) (hh : ∀ x ∈ H π, a x = x)
    (hw : a (weyl π) = weyl π) : a = 1 := by
  let K := a.toMonoidHom.eqLocus (MonoidHom.id (group π))
  have ht : K = ⊤ := U_H_weyl_generate hπ (fun x hx => hu x hx) (fun x hx => hh x hx) hw
  exact MulEquiv.ext (fun x => show x ∈ K from ht.symm ▸ Subgroup.mem_top x)

end GI.Ree
