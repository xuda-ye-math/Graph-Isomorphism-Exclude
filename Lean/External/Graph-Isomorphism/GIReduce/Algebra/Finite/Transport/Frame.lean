module

public import GIReduce.Algebra.Finite.Affine.Add
public import GIReduce.Algebra.Finite.Scalar.Closure
public import GIReduce.Algebra.Finite.Transport.Image

@[expose] public section

/-!
# Data shared by recursive linear transport calls

The faithful permutation domain is unchanged on every subgroup. The
module and the abstract group may both change type. Their coordinates
and generators are part of the input, and the two degrees are read
from these lists and the faithful domain. Solvability is required
only for the image on the current module.
-/

namespace GI.FiniteAlgebra

namespace LinearRight

variable {F G H V : Type*} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V)

def comap (f : H →* G) : LinearRight F H V where
  act g := ρ.act (f g)
  act_one v := by rw [map_one,ρ.act_one]
  act_mul g h v := by rw [map_mul,ρ.act_mul]

@[simp] theorem comap_act (f : H →* G) (g : H) : (ρ.comap f).act g = ρ.act (f g) := rfl

end LinearRight

namespace Dispatch

open Module Transport

universe u v w

structure Frame (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] where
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
  solvable : Group.IsSolvable action.left.range

attribute [instance] Frame.group Frame.eq Frame.add Frame.space Frame.finite

namespace Frame

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] (N : Frame.{u,v} p P)

instance groupFinite : Finite N.G := Finite.of_injective _ N.faithful

def dimension : ℕ := (echelon N.coords.gens N.coords.tests).length

theorem dimension_eq : N.dimension = finrank (ZMod p) N.V := by
  rw [dimension,N.coords.echelon_dimension,N.coords.spans,finrank_top]

theorem dimension_pos_iff : 0 < N.dimension ↔ Nontrivial N.V := by
  rw [dimension_eq,finrank_pos_iff]

def changeVia {W : Type v} [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (ρ : LinearRight (ZMod p) N.G W) (a : Coordinates (ZMod p) W)
    (hs : Group.IsSolvable ρ.left.range) : Frame.{u,v} p P where
  G := N.G
  V := W
  π := N.π
  faithful := N.faithful
  points := N.points
  full := N.full
  gens := N.gens
  generated := N.generated
  action := ρ
  coords := a
  solvable := hs

def change {W : Type v} [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [Group.IsSolvable N.G]
    (ρ : LinearRight (ZMod p) N.G W) (a : Coordinates (ZMod p) W) : Frame.{u,v} p P :=
  N.changeVia ρ a ρ.from_source

def restrict (s : List N.G) : Frame.{u,v} p P where
  G := listGroup s
  V := N.V
  π := N.π.comap (listGroup s).subtype
  faithful := fun _ _ he => Subtype.ext (N.faithful he)
  points := N.points
  full := N.full
  gens := asMembers (listGroup s) s rfl
  generated := asMembers_generated _ _ _
  action := N.action.comap (listGroup s).subtype
  coords := N.coords
  solvable := solvable_range_via N.action.left (listGroup s).subtype _ N.solvable
    fun _ h => h

@[simp] theorem restrict_dimension (s : List N.G) : (N.restrict s).dimension = N.dimension := rfl

abbrev Abelian : Prop := N.action.Commuting ⊤

theorem restrict_abelian {s : List N.G} (h : N.action.Commuting (listGroup s)) :
    (N.restrict s).Abelian := fun g _ k _ => h g.val g.property k.val k.property

end Frame
end Dispatch
end GI.FiniteAlgebra
