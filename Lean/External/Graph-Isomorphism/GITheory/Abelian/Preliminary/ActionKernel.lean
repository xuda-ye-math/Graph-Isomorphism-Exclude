module

public import GITheory.Abelian.Preliminary.Projections

@[expose] public section

/-!
# The action denominator as a coordinate product

Taking all centralizers in the individual kernel factors gives the
kernel of the joint top and conjugation action.
-/

namespace GI.Abelian.Preliminary

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))
    [(product π e E).Normal]

theorem joint_product :
    (joint π e E).ker = product π e (fun i => centralizer (E i : Set (K i))) := by
  ext g
  constructor
  · intro hg
    have hk : g ∈ π.ker := ((joint_ker π e E).le hg).1
    exact (product_iff π e _ ⟨g,hk⟩).mpr
      ((joint_iff π e E ⟨g,hk⟩).mp (MonoidHom.mem_ker.mp hg))
  intro hg
  obtain ⟨x,rfl,hx⟩ := (product_mem π e _).mp hg
  exact MonoidHom.mem_ker.mpr ((joint_iff π e E x).mpr hx)

theorem central_product :
    product π e E ⊓ (joint π e E).ker = product π e (Direct.centers E) := by
  rw [joint_ker,← inf_assoc,inf_eq_left.mpr (product_le π e E),center_product]

end GI.Abelian.Preliminary
