module

public import GITheory.LogSquared.Classical.OnePair

@[expose] public section

/-!
# The odd symplectic central parameter

Use a faithful coordinate action to read the group identities.
Only membership of the explicit isometries and the block action
of the complement have to be verified in a matrix model.
-/

namespace GI.LogSquared.Classical.Twist.Data.Alternating
open Multiplicative

variable {F V H L : Type} [Field F] [AddCommGroup V] [Module F V] [Group H] [Group L]
    (b : Alternating F V) (κ : L →* H) (π : L → (V ≃+ V))
    (m : H →* Equiv.Perm (F × V × F)) (r : V → F → H)

structure PlaneAction : Prop where
  linear : ∀ (z : V) (a : F) (x : V), b.value z (a • x) = a * b.value z x
  injective : Function.Injective m
  row : ∀ z t x, m (r z t) x = b.shear z t x
  block : ∀ l x, m (κ l) x = (x.1,π l x.2.1,x.2.2)
  scale : ∀ l (t : F) x, π l (t • x) = t • π l x
  pair : ∀ l x y, b.value (π l x) (π l y) = b.value x y

variable {b κ π m r} (D : PlaneAction b κ π m r)
include D

theorem PlaneAction.mul (z w : V) (t u : F) :
    r z t * r w u = r (z+w) (t+u+b.value z w) := by
  apply D.injective
  ext1 x
  rw [map_mul,Equiv.Perm.mul_apply,D.row,D.row,D.row,b.shear_mul D.linear]

theorem PlaneAction.block_mul (l : L) (z : V) (t : F) :
    κ l * r z t = r (π l z) t * κ l := by
  apply D.injective
  ext1 x
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,D.row,D.row,D.block,D.block]
  simp only [shear,map_add,D.scale,D.pair]

def PlaneAction.central : Multiplicative F →* H where
  toFun t := r 0 t.toAdd
  map_one' := by
    apply D.injective
    ext1 x
    rw [D.row,map_one m,toAdd_one,shear_zero]
    rfl
  map_mul' t u := by rw [D.mul]; simp

def PlaneAction.parameters : Parameters κ V F where
  center := D.central
  row z := r z 0
  c := b.value
  test := ofAdd 2
  shift := π
  commute z t := by
    change r z 0 * r 0 t.toAdd = r 0 t.toAdd * r z 0
    rw [D.mul,D.mul]
    simp
  multiply z w := by
    change r z 0 * r w 0 = r 0 (b.value z w) * r (z+w) 0
    rw [D.mul,D.mul]
    simp
  central l t := by
    change κ l * r 0 t.toAdd = r 0 t.toAdd * κ l
    rw [D.block_mul,map_zero]
  transport l u := D.block_mul l u 0
  hit := b.odd_hit

theorem PlaneAction.nonscalar (h2 : (2 : F) ≠ 0) :
    ¬ ∃ a : F, ∀ x, m (D.parameters.center D.parameters.test) x = a • x := by
  rintro ⟨a,ha⟩
  have h := congrArg Prod.fst (ha (0,0,1))
  change (m (r 0 2) (0,0,1)).1 = a • (0 : F) at h
  rw [D.row] at h
  exact h2 (by simpa [shear] using h)

end GI.LogSquared.Classical.Twist.Data.Alternating
