module

public import GITheory.Abelian.Types.RegularSize

@[expose] public section

/-!
# One additional homogeneous child for the common denominator

The kernel group is the same faithful image as for any one ordinary
component comparison. The top is trivial. Its simple dimension is
unchanged and even the full carrier has dimension at most u squared.
-/

namespace GI.Abelian.Types.Regular

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} [Finite V]
    (a : Index ρ H) (hs : Semisimple ρ H)

include hs in
theorem representation :
    ∃ t : image a →* (simple a ≃ₗ[F] simple a),
      Function.Injective t ∧ GI.Linear.Irreducible t ∧
      ∀ g, t ((component a).left.rangeRestrict g) = (model a).left g := by
  have he := (MonoidHom.ker_rangeRestrict (component a).left).trans (kernel_eq hs a)
  obtain ⟨t,ht⟩ := Simple.descend _ (component a).left.rangeRestrict_surjective
    (model a).left he.le
  refine ⟨t,?_,?_,ht⟩
  · apply t.ker_eq_bot_iff.mp
    apply bot_unique
    intro x hx
    obtain ⟨g,rfl⟩ := (component a).left.rangeRestrict_surjective x
    have hg : g ∈ (model a).left.ker := (ht g).symm.trans (MonoidHom.mem_ker.mp hx)
    exact MonoidHom.mem_ker.mp (he.ge hg)
  · refine ⟨(irreducible a).nontrivial,fun W hw => (irreducible a).invariant W ?_⟩
    rintro ⟨_,g,rfl⟩ x hx
    change (model a).left g x ∈ W
    rw [← ht]
    exact hw _ _ hx

include hs in
theorem principal :
    Function.Injective (action (component a)).left ∧
    finrank F (component a).operators ≤ degree a ^ 2 ∧
    ∃ t : image a →* (simple a ≃ₗ[F] simple a),
      Function.Injective t ∧ GI.Linear.Irreducible t ∧
      ∃ m : ℕ, 0 < m ∧ ∃ f : (Fin m → simple a) ≃ₗ[F] (component a).operators,
        ∀ (k : image a) x,
          f (fun i => t k⁻¹ (x i)) = (action (component a)).act k (f x) := by
  have := Submodule.nontrivial_iff_ne_bot.mpr (part_nonzero a)
  obtain ⟨n,hp,e,he⟩ := Types.homogeneous hs a
  obtain ⟨t,hi,hir,ht⟩ := representation a hs
  obtain ⟨m,hm,f,hf⟩ := copies e he (restrict_simple (simple_spec a).1)
  refine ⟨faithful _,size e he hp,t,hi,hir,m,hm,f,?_⟩
  intro k x
  obtain ⟨g,rfl⟩ := (component a).left.rangeRestrict_surjective k
  rw [← map_inv,ht]
  simp only [LinearRight.left_apply,inv_inv]
  exact hf g x

end GI.Abelian.Types.Regular
