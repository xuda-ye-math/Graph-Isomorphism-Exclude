module

public import GIReduce.Bound.Height.Normalize.Common

@[expose] public section

/-!
# Checking the shifted equality condition on a short coset

The algorithm tests its representative and the two homogeneous
projections of its generators. A malformed reply can be rejected
before subsequent calls require actual subgroup inclusions.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (u : Perm n) (z : GeneratorCoset (A.Product B))

theorem equal_products (v p : A.Product B) (hv : v ∈ A.equality B u)
    (hp : A.leftMap B p = A.rightMap B p) : p*v ∈ A.equality B u := by
  have ht : A.projection.read p.1 = B.projection.read p.2 :=
    congrArg x.P.read hp
  have he : A.projection.value p.1 = B.projection.value p.2 :=
    congrArg x.P.value hp
  constructor
  · change A.projection.read (p.1*v.1) = B.projection.read (p.2*v.2)
    rw [map_mul,map_mul,ht,hv.1]
  change A.projection.value (p.1*v.1) = B.projection.value (p.2*v.2)*u
  rw [map_mul,map_mul,he,hv.2,mul_assoc]

theorem test_iff :
    z.solutions ⊆ A.equality B u ↔
      z.rep ∈ A.equality B u ∧ ∀ p ∈ z.generators, A.leftMap B p = A.rightMap B p := by
  constructor
  · intro hz
    exact ⟨A.representative B z u hz,
      fun _ h => A.homogeneous B z u hz _ (Subgroup.subset_closure h)⟩
  rintro ⟨hr,h⟩ p hp
  have he : Set.EqOn (A.leftMap B) (A.rightMap B) {p | p ∈ z.generators} := fun _ hy => h _ hy
  have hh := A.equal_products B u z.rep (p*z.rep⁻¹) hr (MonoidHom.eqOn_closure he hp)
  rwa [inv_mul_cancel_right] at hh

variable [DecidableEq Q]

def pairCheck : Bool :=
  decide (A.projection.read z.rep.1 = B.projection.read z.rep.2) &&
  decide (A.projection.value z.rep.1 = B.projection.value z.rep.2*u) &&
  z.generators.all (fun p => decide (A.leftMap B p = A.rightMap B p))

theorem pairCheck_iff : A.pairCheck B u z = true ↔ z.solutions ⊆ A.equality B u := by
  rw [A.test_iff B u z]
  simp only [pairCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  rfl

end GI.Faithful.Linked.Presented.Side
