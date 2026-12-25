module

public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Pattern

@[expose] public section

/-!
# Retaining physical maps at shared endpoints

The successful color test allows choices of all comparison units.
A physical pair for the source or for the target then meets every
prescription with the same correction at each shared center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches

scoped instance cornerSemisimple {A : Type} [Ring A] [Finite A] [IsSemisimpleRing A]
    (i : GI.FiniteAlgebra.Label A) : IsSemisimpleRing (Corner i) :=
  IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr isArtinian_of_finite

namespace Cluster

variable (u : Cluster V x y d o a D)

variable [Module.Finite F W] [DecidableEq F] [IsSemisimpleRing (vertex P R d).coeff]
    (b : ∀ i : (vertex P R d).Center, IndexedBasis F (Corner i))
    (h : u.pattern.colors = Set.univ)

def leaves : Leaves (vertex P R d).motion D.action (center d o a D) :=
  (u.pattern.build _ b h).leaves

variable {g : G} {p r : Wˣ}

theorem retains_source (e : Pass P R x x g p r) (i : D.Index) :
    (vertex P R d).correction (center d o a D i) (allowed d e) ∈
      (u.leaves b h).S i g :=
  ((u.pattern.build _ b h).source_iff i g _).mpr (u.carry_ideal u.source e i)

theorem retains_target (e : Pass P R x y g p r) (i : D.Index) :
    (vertex P R d).correction (center d o a D i) (allowed d e) ∈
      (u.leaves b h).T i g :=
  ((u.pattern.build _ b h).target_iff i g _).mpr (u.carry_ideal u.target e i)

end Cluster

end GI.Auxiliary.SingleExponential.Components.Aggregate
