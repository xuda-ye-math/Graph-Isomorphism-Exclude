module

public import GITheory.Position.Algebra.Cover

@[expose] public section

/-!
# A finite cover for unit-valued sections

A pair consists of a group element and any invertible representative in
its coefficient coset. Closure under multiplication and finiteness give
inverse closure. In particular only one normalizing inclusion is needed.
-/

namespace GI.Position

structure UnitSection (S R : Type*) [Group S] [Ring R] where
  B : Subring R
  s : S → Rˣ
  unital : s 1 = 1
  normalizes : ∀ g : S, ∀ b : B, (↑(s g)⁻¹ : R) * (b : R) * ↑(s g) ∈ B
  defect : ∀ g h : S, ∃ u : Bˣ,
    (s g : R) * ↑(s h) = (s (g*h) : R) * ((u : B) : R)

namespace UnitSection

variable {S R : Type*} [Group S] [Ring R] (D : UnitSection S R)

def twist (g : S) (b : D.B) : D.B := ⟨_,D.normalizes g b⟩

theorem slide (g : S) (b : D.B) :
    (b : R) * (D.s g : R) = (D.s g : R) * (D.twist g b : R) := by
  change _ = (D.s g : R) * (↑(D.s g)⁻¹ * (b : R) * ↑(D.s g))
  rw [← mul_assoc,Units.mul_inv_cancel_left]

theorem product (g h : S) (x y : D.B) :
    ∃ b : D.B, (↑(D.s g) * (x : R)) * (↑(D.s h) * (y : R)) =
      ↑(D.s (g*h)) * (b : R) := by
  obtain ⟨u,hu⟩ := D.defect g h
  refine ⟨↑u * D.twist h x * y,?_⟩
  rw [← mul_assoc, mul_assoc _ (x : R), D.slide, ← mul_assoc, hu]
  simp only [Subring.coe_mul,mul_assoc]

def pairs : Submonoid (S × Rˣ) where
  carrier := {z | ∃ b : D.B, (z.2 : R) = ↑(D.s z.1) * (b : R)}
  one_mem' := ⟨1,show (1 : R) = ↑(D.s 1) * ↑(1 : D.B) by simp [D.unital]⟩
  mul_mem' {x y} hx hy := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    obtain ⟨c,hc⟩ := D.product x.1 y.1 a b
    refine ⟨c,?_⟩
    change (x.2 : R) * (y.2 : R) = ↑(D.s (x.1*y.1)) * (c : R)
    rw [ha,hb,hc]

variable [Finite S] [Finite R]

def group : Subgroup (S × Rˣ) where
  toSubmonoid := D.pairs
  inv_mem' {g} hg := by
    have he : g^(orderOf g - 1) = g⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    exact he ▸ D.pairs.pow_mem hg (orderOf g - 1)

def rep (g : S) : D.group :=
  ⟨(g,D.s g),⟨1,by change (D.s g : R) = ↑(D.s g) * ↑(1 : D.B); simp⟩⟩

theorem kernel (z : D.group) (h : z.val.1 = 1) : (z.val.2 : R) ∈ D.B := by
  obtain ⟨b,hb⟩ := z.property
  rw [hb,h,D.unital,Units.val_one,one_mul]
  exact b.property

theorem normal (z : D.group) (b : D.B) :
    (↑z.val.2⁻¹ : R) * (b : R) * ↑z.val.2 ∈ D.B := by
  have h1 : (↑z.val.2⁻¹ : R) * ↑(D.s z.val.1) ∈ D.B :=
    D.kernel (z⁻¹ * D.rep z.val.1) (inv_mul_cancel z.val.1)
  obtain ⟨a,ha⟩ := z.property
  have h2 := D.B.mul_mem (D.B.mul_mem h1 (D.normalizes z.val.1 b)) a.property
  simp only [mul_assoc,Units.mul_inv_cancel_left,← ha] at h2
  rw [mul_assoc]
  exact h2

def cover : LiftCover D.group S R where
  q := (MonoidHom.fst _ _).comp D.group.subtype
  onto g := ⟨D.rep g,rfl⟩
  act := {
    toFun := fun g => (g.val.2 : R)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  B := D.B
  normalizes g b := by
    have h := D.normal g⁻¹ b
    change (↑((g.val.2)⁻¹)⁻¹ : R) * (b : R) * ↑g.val.2⁻¹ ∈ D.B at h
    rw [inv_inv] at h
    exact h
  kernel := D.kernel
  realizes u := by
    let w : Rˣ := Units.map D.B.subtype.toMonoidHom u
    have h : (1,w) ∈ D.group := by
      refine ⟨u.val,?_⟩
      change ((u : D.B) : R) = ↑(D.s 1) * ((u : D.B) : R)
      rw [D.unital,Units.val_one,one_mul]
    exact ⟨⟨_,h⟩,rfl,rfl⟩

end UnitSection
end GI.Position
