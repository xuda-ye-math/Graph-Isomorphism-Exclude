module

public import Isomorphism.LogSquared.QuotientRAM.Projections
public import GIMachine.Quartic.Affine.Operators.Basis

@[expose] public section

/-! # Recovering the characteristic of an abelian chief factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.ChiefStep

/-- A presented abelian chief factor. The input need not specify a prime,
a dimension or a basis. Both endpoint lists may be redundant. -/
structure Abelian where
  group : Subgroup c.group
  [normal : group.Normal]
  gens : List c.group
  generated : listGroup gens = group
  chief : ChiefStep c.denominator group
  comm : IsMulCommutative (sectionGroup c.denominator group)

attribute [instance] Abelian.normal

namespace Abelian

variable {c} (A : Abelian c)

def upper : Node c where
  group := A.group
  normal := A.normal
  gens := (frame c).domain.reduce A.gens
  generated := ((frame c).domain.reduce_eq _).trans A.generated
  short := (frame c).domain.reduce_bound _

def scan := elementary (frame c) (bottom c) A.upper A.chief.strict A.comm

theorem reached : A.scan.val.upper.group = A.group :=
  (A.chief.gap _ A.scan.val.upper.normal A.scan.val.strict.le A.scan.property).resolve_left
    A.scan.val.strict.ne'

abbrev prime := A.scan.val.q
instance : Fact A.prime.Prime := ⟨A.scan.val.prime⟩

theorem small : A.prime ≤ m := A.scan.val.small.trans_eq (Fintype.card_fin m)

def interval : Elementary (frame c) (bottom c) where
  upper := A.upper
  strict := A.chief.strict
  q := A.prime
  prime := A.scan.val.prime
  small := A.scan.val.small
  comm := A.comm
  powers := by
    have h : ∀ y : sectionGroup c.denominator A.scan.val.upper.group, y ^ A.prime = 1 :=
      A.scan.val.powers
    rw [A.reached] at h
    exact h

def packet :=
  Codec.nat.put m ++ ((Codec.permutation m).list.put (c.generators.map c.group.subtype) ++
    ((Codec.permutation m).list.put (c.relations.map c.group.subtype) ++
      (Codec.permutation m).list.put (A.gens.map c.group.subtype)))

end Abelian

end GI.LogSquared.QuotientChief
end
