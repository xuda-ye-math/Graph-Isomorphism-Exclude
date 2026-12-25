module

public import GITheory.Group.Geck.Coordinates
public import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Relations

@[expose] public section

/-!
# The Geck matrix Lie algebra over a coefficient field

The root pairing retains its integral lattices. Change only the
coefficients of the three generating matrix families.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] (K : Type*) [Field K]

def E (i : b.support) : Matrix (Index b) (Index b) K :=
  (GeckConstruction.e i).map (Int.castRingHom K)

def F (i : b.support) : Matrix (Index b) (Index b) K :=
  (GeckConstruction.f i).map (Int.castRingHom K)

def H (i : b.support) : Matrix (Index b) (Index b) K :=
  (GeckConstruction.h i).map (Int.castRingHom K)

variable (b) in
def adjoint : LieSubalgebra K (Matrix (Index b) (Index b) K) :=
  LieSubalgebra.lieSpan K _ (Set.range (H (b := b) K) ∪ Set.range (E K) ∪ Set.range (F K))

theorem H_mem (i : b.support) : H K i ∈ adjoint b K :=
  LieSubalgebra.subset_lieSpan (Or.inl (Or.inl (Set.mem_range_self i)))

theorem E_mem (i : b.support) : E K i ∈ adjoint b K :=
  LieSubalgebra.subset_lieSpan (Or.inl (Or.inr (Set.mem_range_self i)))

theorem F_mem (i : b.support) : F K i ∈ adjoint b K :=
  LieSubalgebra.subset_lieSpan (Or.inr (Set.mem_range_self i))

end GI.Geck.Bruhat
