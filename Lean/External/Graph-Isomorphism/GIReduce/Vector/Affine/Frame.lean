module

public import GIReduce.Algebra.Finite.Affine.Split
public import GITheory.Group.Composition

@[expose] public section

/-!
# Affine vector problems with bounded composition factors in the image

The original permutation cover can have an unrestricted kernel.
The output records a full fiber in that cover, including all
translations and all elements invisible to the affine action.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra Transport Module

universe u v w

structure Frame (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] (d : ℕ) where
  G : Type u
  [group : Group G]
  [eq : DecidableEq G]
  V : Type v
  [add : AddCommGroup V]
  [space : Module (ZMod p) V]
  [finite : Finite V]
  π : RightAction G P
  faithful : Function.Injective π.toPerm
  points : List P
  full : ∀ x, x ∈ points
  gens : List G
  generated : listGroup gens = ⊤
  action : LinearRight (ZMod p) G V
  coords : Coordinates (ZMod p) V
  bounded : GammaHat d action.left.range

attribute [instance] Frame.group Frame.eq Frame.add Frame.space Frame.finite

variable {p d : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

namespace Frame

variable (N : Frame.{u,v} p P d)

instance groupFinite : Finite N.G := Finite.of_injective _ N.faithful

def width := max N.coords.gens.length N.coords.tests.length

def dimension := (echelon N.coords.gens N.coords.tests).length

theorem dimension_eq : N.dimension = finrank (ZMod p) N.V := by
  rw [dimension,N.coords.echelon_dimension,N.coords.spans,finrank_top]

def asSolvable (h : Group.IsSolvable N.action.left.range) : Dispatch.Frame p P where
  G := N.G
  V := N.V
  π := N.π
  faithful := N.faithful
  points := N.points
  full := N.full
  gens := N.gens
  generated := N.generated
  action := N.action
  coords := N.coords
  solvable := h

end Frame

structure Job (N : Frame.{u,v} p P d) where
  f : N.G → N.V
  cocycle : N.action.Cocycle f
  target : N.V

namespace Job

variable {N : Frame.{u,v} p P d} (x : Job N)

def solutions : Set N.G := {g | x.f g = x.target}

def asSolvable (h : Group.IsSolvable N.action.left.range) : Dispatch.Affine (N.asSolvable h) :=
  ⟨x.f,x.cocycle,x.target⟩

structure Reply where
  answer : Option (GeneratorCoset N.G)
  correct : answers answer = x.solutions
  short : ∀ r, answer = some r → r.generators.length ≤ Nat.card P * Nat.card P

end Job

end GI.Vector.Affine
