module

public import GITheory.Abelian.Types.Joint

@[expose] public section

/-!
# The simple module inside a homogeneous child

The kernel of the child's top acts faithfully and simply on one model.
The full column is a sum of copies of that action. The proof uses the
same lift to compare the model and the column, so the equivalence does
not require a group section of the permutation cover.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable [H.Normal] [Finite V] (a : Index ρ H)

theorem kernel_model (hs : Semisimple ρ H) :
    ∃ t : (read a).ker →* (simple a ≃ₗ[F] simple a),
      Function.Injective t ∧ ∀ g, t (kernelMap a g) = (model a).left g := by
  have he := (kernelMap_kernel a).trans (kernel_eq hs a)
  obtain ⟨t,ht⟩ := Simple.descend _ (kernelMap_surjective a) (model a).left he.le
  refine ⟨t,?_,ht⟩
  apply t.ker_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  obtain ⟨g,rfl⟩ := kernelMap_surjective a x
  have hg : g ∈ (model a).left.ker := (ht g).symm.trans (MonoidHom.mem_ker.mp hx)
  exact MonoidHom.mem_ker.mp (he.ge hg)

theorem child (hs : Semisimple ρ H) :
    ∃ t : (read a).ker →* (simple a ≃ₗ[F] simple a),
      Function.Injective t ∧ GI.Linear.Irreducible t ∧
      ∃ n : ℕ, 0 < n ∧ ∃ e : (Fin n → simple a) ≃ₗ[F] part a,
        ∀ (k : (read a).ker) x,
          e (fun i => t k⁻¹ (x i)) = (localLinear a).act k.val (e x) := by
  obtain ⟨t,hi,ht⟩ := kernel_model a hs
  obtain ⟨n,hp,e,he⟩ := homogeneous hs a
  refine ⟨t,hi,?_,n,hp,e,?_⟩
  · refine ⟨(irreducible a).nontrivial,fun W hw => (irreducible a).invariant W ?_⟩
    rintro ⟨_,g,rfl⟩ x hx
    change (model a).left g x ∈ W
    rw [← ht]
    exact hw _ _ hx
  · intro k x
    obtain ⟨g,rfl⟩ := kernelMap_surjective a k
    rw [← map_inv,ht,localLinear_kernel]
    simp only [LinearRight.left_apply,inv_inv]
    exact he g x

omit [H.Normal] in
theorem column_rank (hs : Semisimple ρ H) :
    ∃ n : ℕ, 0 < n ∧ finrank F (part a) = n * degree a := by
  obtain ⟨n,hp,e,_⟩ := homogeneous hs a
  exact ⟨n,hp,by rw [← e.finrank_eq,finrank_pi_fintype]; simp [degree]⟩

end GI.Abelian.Types
