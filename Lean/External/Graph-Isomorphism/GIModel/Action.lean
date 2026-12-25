module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

/-!
# Right actions and exact transporter answers

G1 uses the action of the product `g * h` in the order `g` then `h`. Mathlib
composes permutations in the other order. The adapter below inverts each
permutation once, including when converting a right action back to a homomorphism.
-/

namespace GI

/-- Right action with an explicit carrier, so that several actions of the same
group on the same domain can be used in one proof. -/
@[ext]
structure RightAction (G : Type*) [Group G] (X : Type*) where
  act : X → G → X
  act_one : ∀ x, act x 1 = x
  act_mul : ∀ x g h, act x (g * h) = act (act x g) h

namespace RightAction

attribute [simp] act_one

variable {G H X Y : Type*} [Group G] [Group H] (ρ : RightAction G X)

@[simp] theorem act_inv (x : X) (g : G) : ρ.act (ρ.act x g) g⁻¹ = x := by
  rw [← ρ.act_mul, mul_inv_cancel, ρ.act_one]

@[simp] theorem inv_act (x : X) (g : G) : ρ.act (ρ.act x g⁻¹) g = x := by
  rw [← ρ.act_mul, inv_mul_cancel, ρ.act_one]

theorem act_eq_iff (x y : X) (g : G) : ρ.act x g = y ↔ ρ.act y g⁻¹ = x := by
  constructor
  · rintro rfl
    exact ρ.act_inv x g
  · rintro rfl
    exact ρ.inv_act y g

/-- The bijection on points in the direction used by a matching witness. -/
def actEquiv (g : G) : Equiv.Perm X where
  toFun x := ρ.act x g
  invFun x := ρ.act x g⁻¹
  left_inv x := ρ.act_inv x g
  right_inv x := ρ.inv_act x g

@[simp] theorem actEquiv_apply (g : G) (x : X) : ρ.actEquiv g x = ρ.act x g := rfl

theorem actEquiv_mul (g h : G) : ρ.actEquiv (g * h) = ρ.actEquiv h * ρ.actEquiv g := by
  ext x
  exact ρ.act_mul x g h

/-- Read a permutation representation as a right action. -/
def ofPerm (φ : G →* Equiv.Perm X) : RightAction G X where
  act x g := (φ g)⁻¹ x
  act_one x := by rw [map_one, inv_one, Equiv.Perm.one_apply]
  act_mul x g h := by rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

@[simp] theorem ofPerm_act (φ : G →* Equiv.Perm X) (x : X) (g : G) :
    (ofPerm φ).act x g = (φ g)⁻¹ x := rfl

/-- The permutation representation of a right action. -/
def toPerm : G →* Equiv.Perm X where
  toFun g := ρ.actEquiv g⁻¹
  map_one' := by ext x; simp [Equiv.Perm.one_apply]
  map_mul' g h := by rw [mul_inv_rev, ρ.actEquiv_mul]

@[simp] theorem toPerm_apply (g : G) (x : X) : ρ.toPerm g x = ρ.act x g⁻¹ := rfl

@[simp] theorem inv_toPerm_apply (g : G) (x : X) : (ρ.toPerm g)⁻¹ x = ρ.act x g := by
  rw [← map_inv, toPerm_apply, inv_inv]

@[simp] theorem ofPerm_toPerm : ofPerm ρ.toPerm = ρ := by
  ext x g
  exact ρ.inv_toPerm_apply g x

@[simp] theorem toPerm_ofPerm (φ : G →* Equiv.Perm X) : (ofPerm φ).toPerm = φ := by
  ext g x
  rw [toPerm_apply, ofPerm_act, map_inv, inv_inv]

/-- Pull the action back along a homomorphism. This includes restriction to
a subgroup and the action of a cover through its quotient. -/
def comap (f : H →* G) : RightAction H X where
  act x h := ρ.act x (f h)
  act_one x := by rw [map_one, ρ.act_one]
  act_mul x g h := by rw [map_mul, ρ.act_mul]

@[simp] theorem comap_act (f : H →* G) (x : X) (g : H) :
    (ρ.comap f).act x g = ρ.act x (f g) := rfl

/-- Simultaneous action on ordered pairs. -/
def prod (σ : RightAction G Y) : RightAction G (X × Y) where
  act p g := (ρ.act p.1 g, σ.act p.2 g)
  act_one p := by simp
  act_mul p g h := by rw [ρ.act_mul, σ.act_mul]

@[simp] theorem prod_act (σ : RightAction G Y) (p : X × Y) (g : G) :
    (ρ.prod σ).act p g = (ρ.act p.1 g, σ.act p.2 g) := rfl

/-- The subgroup preserving every color of a string. -/
def colorStabilizer (a : X → Y) : Subgroup G where
  carrier := {g | ∀ x, a x = a (ρ.act x g)}
  one_mem' x := by rw [ρ.act_one]
  mul_mem' {g h} hg hh x := by
    rw [ρ.act_mul]
    exact (hg x).trans (hh (ρ.act x g))
  inv_mem' {g} hg x := by
    simpa using (hg (ρ.act x g⁻¹)).symm

@[simp] theorem mem_colorStabilizer (a : X → Y) (g : G) :
    g ∈ ρ.colorStabilizer a ↔ ∀ x, a x = a (ρ.act x g) := Iff.rfl

/-- Stabilizer of a single point. -/
def stabilizer (x : X) : Subgroup G where
  carrier := {g | ρ.act x g = x}
  one_mem' := ρ.act_one x
  mul_mem' {g h} hg hh := by
    change ρ.act x g = x at hg
    change ρ.act x (g * h) = x
    rw [ρ.act_mul, hg]
    exact hh
  inv_mem' {g} hg := (ρ.act_eq_iff x x g).mp hg

@[simp] theorem mem_stabilizer (x : X) (g : G) :
    g ∈ ρ.stabilizer x ↔ ρ.act x g = x := Iff.rfl

end RightAction

/-- The right coset `K u`, as a set in the ambient group. -/
def RightSet {G : Type*} [Group G] (K : Subgroup G) (u : G) : Set G :=
  {x | x * u⁻¹ ∈ K}

/-- Failure or a subgroup and representative for the complete solution set. -/
abbrev CosetAnswer (G : Type*) [Group G] := Option (Subgroup G × G)

/-- The specification forgets the choice of representative. -/
def CosetAnswer.solutions {G : Type*} [Group G] : CosetAnswer G → Set G
  | none => ∅
  | some (K, u) => RightSet K u

end GI
