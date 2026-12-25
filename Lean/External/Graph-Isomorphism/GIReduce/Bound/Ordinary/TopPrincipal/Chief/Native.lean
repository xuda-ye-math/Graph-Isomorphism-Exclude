module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Normal

@[expose] public section

/-!
# The native algebras of a complete chief series

The common coefficient field is the full commutant of the original action.
Every stage retains its original operators on the same vector space.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

include C in
theorem nontrivial : Nontrivial N.V :=
  N.dimension_pos_iff.mp C.positive

def native (i : Fin (C.n+1)) : Subalgebra N.powerBase.K (End N.powerBase.K N.V) :=
  Algebra.adjoin N.powerBase.K
    (Set.range fun u : (C.level i).group => N.powerBase.representation.act u.val)

theorem native_mono : Monotone C.native :=
  fun _ _ h => adjoin_mono _ (C.mono h)

theorem first_native : C.native 0 = ⊥ := adjoin_trivial _ _ C.first

theorem native_normalizes (i : Fin (C.n+1)) (g : N.G) :
    (C.native i).map
      (LinearEquiv.conjAlgEquiv N.powerBase.K (N.powerBase.representation.equiv g)).toAlgHom =
      C.native i :=
  normal_adjoin _ _ g

theorem native_coordinates (i : Fin (C.n+1)) :
    ∃ (n : ℕ) (_ : NeZero n), n ^ 2 = N.action.slotDegree (C.level i).group ∧
      Nonempty (End N.powerBase.K (Fin n → N.powerBase.K) ≃ₐ[N.powerBase.K] C.native i) := by
  obtain ⟨n,f,hn,hd,hi,hf⟩ := N.normal_matrix C.simple C.positive _ (C.center i)
  refine ⟨n,hn,hd,⟨?_⟩⟩
  exact Matrix.toLinAlgEquiv'.symm.trans ((AlgEquiv.ofInjective f hi).trans
    (Subalgebra.equivOfEq _ _ hf))

theorem native_matrix (i : Fin (C.n+1)) :
    ∃ n : ℕ, Nonempty (End N.powerBase.K (Fin n → N.powerBase.K) ≃ₐ[N.powerBase.K]
      C.native i) := by
  obtain ⟨n,_,_,h⟩ := C.native_coordinates i
  exact ⟨n,h⟩

theorem native_rank (i : Fin (C.n+1)) :
    finrank N.powerBase.K (C.native i) = N.action.slotDegree (C.level i).group := by
  obtain ⟨n,_,hd,⟨e⟩⟩ := C.native_coordinates i
  rw [← e.toLinearEquiv.finrank_eq,← hd,Module.finrank_linearMap,finrank_pi,
    Fintype.card_fin,sq]

end GI.Vector.Affine.Frame.Chief
