module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Split
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

/-!
# One choice of matrix coordinates over every extension

The representation of the native matrix algebra can be fixed before
the working field is chosen. On every extension, scalar extension of
the operators agrees with entrywise extension of the matrices. This
condition determines the entire algebra map.
-/

namespace GI.Vector.Affine.Frame

open Module TensorProduct

namespace SlotMatrix

variable {K : Type} [Field K] (E : Type) [Field E] [Algebra K E] {n : ℕ}
    {V : Type} [AddCommGroup V] [Module K V]

theorem extend_unique [NeZero n] [Nontrivial V] [Module.Finite K V]
    (f : Matrix (Fin n) (Fin n) K →ₐ[K] End K V) {I : Type} (x : I → End K V)
    (hf : f.range = Algebra.adjoin K (Set.range x)) :
    ∃! g : End E (Fin n → E) →ₐ[E] End E (E ⊗[K] V),
      Function.Injective g ∧
      g.range = Algebra.adjoin E (Set.range fun i => (x i).baseChange E) ∧
      ∀ m, g (Matrix.toLinAlgEquiv' (m.map (algebraMap K E))) = (f m).baseChange E := by
  have : Nontrivial (E ⊗[K] V) := finrank_pos_iff.mp (by
    rw [finrank_baseChange]
    exact finrank_pos)
  let b := End.baseChangeHom K E V
  let h := AlgHom.liftEquiv K E _ _ (b.comp f)
  let e := (tensorMatrix K E n).trans Matrix.toLinAlgEquiv'
  let g := h.comp e.symm.toAlgHom
  have ht (m : Matrix (Fin n) (Fin n) K) :
      e (1 ⊗ₜ[K] m) = Matrix.toLinAlgEquiv' (m.map (algebraMap K E)) := by
    apply congrArg Matrix.toLinAlgEquiv'
    change (matrixEquivTensor (Fin n) K E).symm (1 ⊗ₜ[K] m) = _
    rw [matrixEquivTensor_apply_symm,one_smul]
  have hg (m : Matrix (Fin n) (Fin n) K) :
      g (Matrix.toLinAlgEquiv' (m.map (algebraMap K E))) = (f m).baseChange E := by
    rw [← ht]
    change h (e.symm (e (1 ⊗ₜ[K] m))) = _
    rw [e.symm_apply_apply]
    exact one_smul E (b (f m))
  have hi' : Function.Injective (g ∘ Matrix.toLinAlgEquiv') :=
    (g.comp Matrix.toLinAlgEquiv'.toAlgHom).toRingHom.injective
  have hi : Function.Injective g := hi'.of_comp_right Matrix.toLinAlgEquiv'.surjective
  have : Module.Finite E g.range := Module.Finite.equiv (AlgEquiv.ofInjective g hi).toLinearEquiv
  refine ⟨g,⟨hi,?_,hg⟩,?_⟩
  · apply Eq.symm
    refine Subalgebra.eq_of_le_of_finrank_eq (K := E) (L := End E (E ⊗[K] V))
      (E := g.range) ?_ ?_
    · apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      have hx : x i ∈ f.range := by
        rw [hf]
        exact Algebra.subset_adjoin (Set.mem_range_self i)
      obtain ⟨m,hm⟩ := hx
      exact ⟨Matrix.toLinAlgEquiv' (m.map (algebraMap K E)),(hg m).trans (congrArg b hm)⟩
    · obtain ⟨u,hu,hu'⟩ := extend E f x hf
      rw [← hu']
      change finrank E (LinearMap.range u.toLinearMap) = finrank E (LinearMap.range g.toLinearMap)
      rw [LinearMap.finrank_range_of_inj (f := u.toLinearMap) hu,
        LinearMap.finrank_range_of_inj (f := g.toLinearMap) hi]
  · rintro u ⟨_,_,hu⟩
    have eq : u.comp e.toAlgHom = h := by
      apply Algebra.TensorProduct.ext_ring
      apply AlgHom.ext
      intro m
      change u (e (1 ⊗ₜ[K] m)) = h (1 ⊗ₜ[K] m)
      rw [ht,hu]
      exact (one_smul E (b (f m))).symm
    apply AlgHom.ext
    intro a
    change u a = h (e.symm a)
    rw [← eq,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,e.apply_symm_apply]

end SlotMatrix

namespace SelectedSlot

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (s : SelectedSlot N) (he : IsField (N.action.intertwiners ⊤))

include he in
theorem uniform_split :
    let K := N.powerBase.K
    ∃ (n : ℕ) (f : Matrix (Fin n) (Fin n) K →ₐ[K] End K N.V),
      2 ≤ n ∧ n ^ 2 = N.action.slotDegree s.U ∧ Function.Injective f ∧
      f.range = Algebra.adjoin K (Set.range fun u : s.U =>
        N.powerBase.representation.act u.val) ∧
      ∀ (E : Type) [Field E] [Algebra K E],
        ∃! g : End E (Fin n → E) →ₐ[E] End E (E ⊗[K] N.V),
          Function.Injective g ∧
          g.range = Algebra.adjoin E (Set.range fun u : s.U =>
            (FourthPower.change E N.powerBase.representation).act u.val) ∧
          ∀ m, g (Matrix.toLinAlgEquiv' (m.map (algebraMap K E))) = (f m).baseChange E := by
  obtain ⟨n,f,hn,hd,hi,hf⟩ := s.native_matrix he
  have := s.nontrivial
  have : NeZero n := ⟨by omega⟩
  refine ⟨n,f,hn,hd,hi,hf,?_⟩
  intro E _ _
  exact SlotMatrix.extend_unique E f (fun u : s.U => N.powerBase.representation.act u.val) hf

end SelectedSlot
end GI.Vector.Affine.Frame
