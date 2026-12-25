module

public import GIReduce.LogSquared.Positions.StackSolve

@[expose] public section

/-!
# Explicit coordinates for the cyclic test on the original label group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Stack
variable {F S V R : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [AddCommGroup R] [Module F R]

variable {k n : ℕ} {U W : Submodule F V} (b : Basis (Fin k) F U)
    (c : Basis (Fin k) F W) (ρ : ProjectiveRight F S V)

def rowBasis (a : Basis (Fin n) F V) (k : ℕ) :
    Basis (Fin (k*n)) F (Rows F V k) :=
  ((Pi.basisFun F (Fin k)).linearMap a).reindex
    ((Equiv.prodComm _ _).trans finProdFinEquiv)

def matrices (F : Type) [Field F] (k : ℕ) : Basis (Fin (k*k)) F (End F (Fin k → F)) :=
  (Pi.basisFun F (Fin k)).end.reindex finProdFinEquiv

def space (x : Rows F V k) := rowSpan F (cyclicRows (matrices F k) x)

theorem space_length (x : Rows F V k) :
    (cyclicRows (matrices F k) x).length = k*k := cyclicRows_length _ _

theorem mixed_iff (x y : Rows F V k) :
    mixedSet (action (Fin k → F) ρ) (End F (Fin k → F)) x y =
      {g | (action (Fin k → F) ρ).subspaces.act (space x) g = space y} :=
  mixedSet_eq _ (matrices F k) (fun _ _ _ => rfl) _ _

theorem stacked :
    {g | (action (Fin k → F) ρ).subspaces.act (space (frame b)) g = space (frame c)} =
      {g | U.map (ρ.act g).toLinearMap = W} :=
  (mixed_iff ρ (frame b) (frame c)).symm.trans (label_set b ρ c)

end Stack

end Mixed
end GI.LogSquared.Positions
end

