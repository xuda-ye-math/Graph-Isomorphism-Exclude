module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Split
public import GIReduce.Vector.Selection.Descent
public import GIReduce.Position.Batches.Mixed.Domain

@[expose] public section

/-!
# A scalar mixed node for a coordinate stabilizer

Use the actual image of the restricted stabilizer as the acting group.
Its faithful domain is the disjoint union of the local regular domains,
including one point per retained letter. Passing to the image does not
discard scalar information from the genuine action on the original group.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action

open GI.FiniteAlgebra GI.Position.Batches GI.Position.Batches.Mixed Module MulOpposite

variable {p d t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    {C : Chart N} {i : Fin C.count} {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]

/-- Finite lists used to present the mixed wreath group. No list of all
ambient wreath elements is required. -/
structure RosterData (Y : Layout G X ι) (t : ℕ) where
  positions : List X
  complete : ∀ x, x ∈ positions
  distinct : positions.Nodup
  localList : ∀ x, List (Y.locals (Y.color x))
  full : ∀ x g, g ∈ localList x
  sizes : ∀ x, Nat.card (Y.locals (Y.color x)) ≤ 2^t
  ambient : List Y.ambient
  ambient_top : listGroup ambient = ⊤

/-- The stabilizer homomorphism and extension use the same coordinates as
the original linear action, up to a scalar that can depend on the element. -/
structure Formal (A : C.Action i F V) (K : Subgroup (C.labels.stabilizer i))
    (Y : Layout G X ι) (t : ℕ) extends RosterData Y t where
  map : K →* Y.ambient
  gens : List K
  generated : listGroup gens = ⊤
  model : ProjectiveRight F Y.ambient V
  one : ∀ x, model.act 1 x = x
  disjoint : ∀ I J : Finset X, Disjoint I J →
    ∀ g ∈ Y.batch I, Y.LocalOnly g → ∀ h ∈ Y.batch J, Y.LocalOnly h →
      ∀ x, model.act g (model.act h x) = model.act h (model.act g x)
  factor : ∀ k : K, ∃ c : Fˣ, ∀ x, model.act (map k) x = (c : F) • A.ρ.act k.val x
  n : ℕ
  basis : Basis (Fin n) F V

namespace Formal

variable {A : C.Action i F V} {K : Subgroup (C.labels.stabilizer i)}
    {Y : Layout G X ι} (D : A.Formal K Y t)

abbrev φ : K →* D.map.range := D.map.rangeRestrict

theorem onto : Function.Surjective D.φ := D.map.rangeRestrict_surjective

def presentation : Presentation Y D.map.range.subtype Y.Point t where
  domain := Y.domain D.positions D.localList D.complete D.full
  positions := D.positions
  complete := D.complete
  distinct := D.distinct
  ambient := D.ambient
  ambient_top := D.ambient_top
  actual := D.gens.map D.φ
  actual_top := by
    rw [listGroup_map,D.generated,Subgroup.map_top_of_surjective _ D.onto]
  injective := D.map.range.subtype_injective
  sizes := D.sizes

@[instance_reducible] def pointType [DecidableEq G] : Fintype Y.Point :=
  Fintype.ofList D.presentation.domain.points D.presentation.domain.complete

include D in
theorem pointBound [Finite G] : Nat.card Y.Point ≤ Fintype.card X * 2^t :=
  Y.degree D.sizes

def rightScalars (F : Type) [Field F] : Fᵐᵒᵖ →+* F where
  toFun := unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := mul_comm _ _

local instance rightModule : Module Fᵐᵒᵖ V :=
  Module.compHom V (rightScalars F)

local instance rightTower : IsScalarTower F Fᵐᵒᵖ V :=
  ⟨fun c r x => mul_smul c (unop r) x⟩

def context : Context F Y.ambient V F where
  action := D.model
  one := D.one
  commutes g x c := map_smul (D.model.act g) c x

variable (v w : V) (g : C.labels.stabilizer i)

def node : Node.{0} G ι Y.Point F t where
  X := X
  A := Y
  L := D.map.range
  finiteL := Finite.of_surjective _ D.onto
  η := D.map.range.subtype
  R := D.presentation
  V := V
  C := F
  D := D.context
  hc := D.disjoint
  x := v
  y := A.ρ.act g⁻¹ w
  n := D.n
  m := 1
  b := D.basis
  a := Basis.singleton (Fin 1) F

theorem actual_length : (D.node v w g).R.actual.length = D.gens.length := List.length_map D.φ

theorem same (u : K) : D.φ u ∈ (D.node v w g).solutions ↔ u ∈ A.test v w K g := by
  change (∃ a : Fˣ, (a : F) • D.model.act (D.map u) v = A.ρ.act g⁻¹ w) ↔ _
  obtain ⟨c,hc⟩ := D.factor u
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a*c,by rw [Units.val_mul,mul_smul,← hc,ha]⟩
  rintro ⟨a,ha⟩
  refine ⟨a*c⁻¹,?_⟩
  rw [hc,← mul_smul,← Units.val_mul,inv_mul_cancel_right,ha]

theorem gamma (hg : GammaHat d N.G) : Gamma d (D.node v w g).initialGroup :=
  Gamma.of_surjective _ (MonoidHom.rangeRestrict_surjective (Y.outer D.map.range.subtype))
    (Gamma.of_surjective _ D.onto ((hg.gamma.subgroup _).subgroup K))

end Formal
end GI.Vector.Affine.Frame.Coordinate.Chart.Action
