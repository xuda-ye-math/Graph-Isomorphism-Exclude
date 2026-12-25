module

public import GITheory.Group.Height.Outer.Geck.Line.Basic
public import GITheory.Group.Height.Outer.Geck.Positive.Orbits
public import GITheory.Group.Height.Outer.Geck.Weyl.FixedGroup

@[expose] public section

/-!
# Absolute and fixed root blocks

All root subgroups in a diagram orbit are viewed inside the same
ambient matrix group. The fixed block is the intersection of their
join with the fixed matrix group.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]

variable [Fintype ι] [P.IsReduced] (D : Diagram b)

def orbitBlock (D : Diagram b) (K : Type*) [Field K] (O : Orb D) :
    Subgroup (Rep b K) :=
  ⨆ i, ⨆ _ : i ∈ O.val, (frame b K i).root

theorem root_le_orbitBlock (K : Type*) [Field K] (O : Orb D) {i : ι} (hi : i ∈ O.val) :
    (frame b K i).root ≤ orbitBlock D K O :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

variable [Finite K] (τ : RingAut K)

def fixedBlock (O : Orb D) : Subgroup (Rep b K) :=
  orbitBlock D K O ⊓ fixedGroup D τ

def fixedN : Subgroup (Rep b K) :=
  monomial b K ⊓ fixedGroup D τ

def fixedH : Subgroup (Rep b K) :=
  diagonal b K ⊓ fixedGroup D τ

end GI.Geck.Bruhat
end
