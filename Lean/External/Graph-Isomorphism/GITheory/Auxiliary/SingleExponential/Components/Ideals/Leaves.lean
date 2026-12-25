module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Motion
public import GITheory.Auxiliary.SingleExponential.Components.Exact

@[expose] public section

/-!
# Prescriptions from a moving family of one-sided ideals

At a successful dimension test use one comparison per movement and
one target transfer at the identity. The remaining freedom at a
source ideal is exactly the unit group of its preserving algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open GI.Auxiliary.SingleExponential.Operators

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]

structure Pattern (F : Type*) [Field F] (ρ : RightAction G I)
    (C : I → Type*) [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (σ : RightAction G Z) (c : Z → I) (d : Hand) where
  equivariance : ∀ z g, c (σ.act z g) = ρ.act (c z) g
  X : ∀ z, Submodule F (C (c z))
  Y : ∀ z, Submodule F (C (c z))
  first : ∀ z, stable d (X z)
  second : ∀ z, stable d (Y z)
  pos : ∀ z, X z ≠ ⊥
  proper : ∀ z, X z ≠ ⊤

variable {σ : RightAction G Z} {c : Z → I} {d : Hand} (M : Motion F ρ C)
    (P : Pattern F ρ C σ c d)

include P in
theorem Pattern.step (z : Z) (g : G) : ρ.act (c z) g = c (σ.act z g) :=
  (P.equivariance z g).symm

structure Matches where
  u : ∀ z, G → (C (c z))ˣ
  v : ∀ z, (C (c z))ˣ
  source : ∀ z g, Maps (P.X z) (P.X (σ.act z g)) (carry (M.pull (P.step z g)) (u z g))
  target : ∀ z, Maps (P.X z) (P.Y z) (carry (M.pull (ρ.act_one (c z))) (v z))

namespace Matches

variable {P M} (A : Matches M P)

theorem at_end (z w : Z) (g : G) (e : σ.act z g = w) :
    Maps (P.X z) (P.X w)
      (carry (M.pull ((P.step z g).trans (congrArg c e))) (A.u z g)) := by
  subst w
  exact A.source z g

theorem transfer (z : Z) (g : G) :
    Maps (P.X z) (P.Y (σ.act z g)) (carry (M.pull (P.step z g))
      (M.mul (P.step z g) (ρ.act_one _) (A.u z g) (A.v (σ.act z g)))) := by
  simpa only [mul_one] using maps_product M (A.source z g) (A.target (σ.act z g))

variable [∀ i, IsSimpleRing (C i)]

def leaves : Leaves M σ c where
  equivariance := P.equivariance
  K z := preserve d (P.X z)
  proper z := proper _ _ (P.first z) (P.pos z) (P.proper z)
  U := A.u
  V := A.v
  identity z := Maps.ratio (P.first z) (maps_identity M _ _) (A.at_end z z 1 (σ.act_one z))
  product z g h := Maps.ratio (P.first z)
    (maps_product M (A.source z g) (A.source (σ.act z g) h))
    (A.at_end z _ (g*h) (σ.act_mul z g h))
  normal z g := Maps.preserve_iff (A.source z g) d

variable [∀ i, Finite (C i)]

theorem source_iff (z : Z) (g : G) (a : (C (c z))ˣ) :
    a ∈ A.leaves.S z g ↔
      Maps (P.X z) (P.X (σ.act z g)) (carry (M.pull (P.step z g)) a) :=
  ⟨Maps.change (P.first z) (A.source z g),fun h => Maps.ratio (P.first z) h (A.source z g)⟩

theorem target_iff (z : Z) (g : G) (a : (C (c z))ˣ) :
    a ∈ A.leaves.T z g ↔
      Maps (P.X z) (P.Y (σ.act z g)) (carry (M.pull (P.step z g)) a) := by
  rw [Leaves.target_iff]
  exact ⟨Maps.change (P.first z) (A.transfer z g),
    fun h => Maps.ratio (P.first z) h (A.transfer z g)⟩

end Matches

end GI.Auxiliary.SingleExponential.Components.Ideals
