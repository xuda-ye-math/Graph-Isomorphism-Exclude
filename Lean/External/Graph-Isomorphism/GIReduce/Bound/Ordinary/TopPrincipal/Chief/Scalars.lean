module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Native
public import GIReduce.Vector.Affine.Cuts.Select

@[expose] public section

/-!
# The ordered scalar basis of a simple affine frame

The centralizer calculation produces a basis of the same endomorphisms
that act as scalars on the native space. Transporting this basis uses only
the equality of the two centralizers and the definition of the power base.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open Module GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d)

def scalarDegree :=
  (centralRows N.coords.endomorphisms.elimBasis
    (fun i => (N.opBasis i).val)).length

def scalarOperators : Basis (Fin N.scalarDegree) (ZMod p)
    (N.action.commutant N.opBasis) :=
  N.commutantBasis

namespace Chief

variable {N} (C : N.Chief)

def identify :
    {e : (N.action.commutant N.opBasis) ≃ₐ[ZMod p] N.powerBase.K //
      ∀ (a : N.action.commutant N.opBasis) (x : N.V), (e a) • x = a.val x} := by
  rw [N.powerBase_simple C.simple C.positive]
  exact ⟨Subalgebra.equivOfEq _ _ (N.action.commutant_eq N.opBasis),fun _ _ => rfl⟩

def scalars : (N.action.commutant N.opBasis) ≃ₐ[ZMod p] N.powerBase.K :=
  C.identify.val

theorem scalars_apply (a : N.action.commutant N.opBasis) (x : N.V) :
    C.scalars a • x = a.val x :=
  C.identify.property a x

def scalarBasis : Basis (Fin N.scalarDegree) (ZMod p) N.powerBase.K :=
  N.scalarOperators.map C.scalars.toLinearEquiv

theorem scalarBasis_apply (i : Fin N.scalarDegree) (x : N.V) :
    C.scalarBasis i • x = (N.scalarOperators i).val x := by
  rw [scalarBasis,Basis.map_apply]
  exact C.scalars_apply _ _

include C in
theorem scalarDegree_mul :
    N.scalarDegree * finrank N.powerBase.K N.V = N.dimension := by
  rw [← N.powerBase.dim_mul,finrank_eq_card_basis C.scalarBasis,Fintype.card_fin]

end Chief
end GI.Vector.Affine.Frame
