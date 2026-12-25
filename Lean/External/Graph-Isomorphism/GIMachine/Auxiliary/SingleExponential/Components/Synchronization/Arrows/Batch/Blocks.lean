module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Basis
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-!
# Ordered coordinates for a head followed by equal-width vector blocks
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open Module GI.Auxiliary.SingleExponential.Linearization

variable {p n k m : ℕ} [Fact p.Prime] {K : Type}
    [AddCommGroup K] [Module (ZMod p) K]
    {V : Fin k → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (ZMod p) (V j)]

namespace Blocks

def index (k m : ℕ) : ((_: Fin k) × Fin m) ≃ Fin (k*m) :=
  (Equiv.sigmaEquivProd (Fin k) (Fin m)).trans finProdFinEquiv

def tail (b : ∀ j, Basis (Fin m) (ZMod p) (V j)) :
    Basis (Fin (k*m)) (ZMod p) (∀ j, V j) :=
  (Pi.basis b).reindex (index k m)

theorem coordinate (b : ∀ j, Basis (Fin m) (ZMod p) (V j)) (x : ∀ j, V j)
    (j : Fin k) (r : Fin m) :
    (tail b).repr x (index k m ⟨j,r⟩) = (b j).repr (x j) r := by
  simp only [tail,Basis.repr_reindex_apply,Equiv.symm_apply_apply,Pi.basis_repr]

theorem locate (b : ∀ j, Basis (Fin m) (ZMod p) (V j)) (x : ∀ j, V j) (r : Fin (k*m)) :
    (tail b).repr x r = (b r.divNat).repr (x r.divNat) r.modNat := by
  have h := coordinate b x r.divNat r.modNat
  rwa [show index k m ⟨r.divNat,r.modNat⟩ = r from (index k m).apply_symm_apply r] at h

end Blocks

abbrev blockBasis (a : Basis (Fin n) (ZMod p) K) (b : ∀ j, Basis (Fin m) (ZMod p) (V j)) :
    Basis (Fin (n+k*m)) (ZMod p) (K × (∀ j, V j)) :=
  productBasis a (Blocks.tail b)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
