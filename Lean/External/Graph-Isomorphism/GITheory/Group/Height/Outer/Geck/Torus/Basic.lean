module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-!
# Root groups carrying torus characters

Each root group has an additive parametrization by its own field.
Conjugation by the torus multiplies this parameter by a character.
The square-image and separation conditions play different roles.
Only the roots on one side of a choice of positives need separation.
-/

namespace GI.Geck.Bruhat

variable {G I J : Type*} [Group G]

structure RootWeights (H : Subgroup G) (X : I → Subgroup G)
    (F : I → Type*) [∀ i, Field (F i)] where
  x : ∀ i, F i → G
  add : ∀ i a b, x i (a+b) = x i a * x i b
  inj : ∀ i, Function.Injective (x i)
  mem : ∀ i g, g ∈ X i ↔ ∃ a, x i a = g
  χ : ∀ i, H →* (F i)ˣ
  scale : ∀ i (h : H) a, h.val * x i a * h.val⁻¹ = x i ((χ i h).val * a)

namespace RootWeights

variable {H : Subgroup G} {X : I → Subgroup G} {F : I → Type*} [∀ i, Field (F i)]
    (w : RootWeights H X F)

def reindex (e : J → I) : RootWeights H (fun j => X (e j)) (fun j => F (e j)) where
  x j := w.x (e j)
  add j := w.add (e j)
  inj j := w.inj (e j)
  mem j := w.mem (e j)
  χ j := w.χ (e j)
  scale j := w.scale (e j)

def Squares : Prop := ∀ i (a : (F i)ˣ), ∃ h, w.χ i h = a^2

def Separated : Prop := ∀ i j, i ≠ j → ∃ h, w.χ i h = 1 ∧ w.χ j h ≠ 1

theorem x_zero (i : I) : w.x i 0 = 1 := by
  apply mul_left_cancel (a := w.x i 0)
  rw [← w.add,add_zero,mul_one]

theorem x_one_ne (i : I) : w.x i 1 ≠ 1 :=
  fun he => one_ne_zero (w.inj i (he.trans (w.x_zero i).symm))

theorem x_mem (i : I) (a : F i) : w.x i a ∈ X i := (w.mem i _).mpr ⟨a,rfl⟩

theorem fixes (i : I) (h : H) (hh : w.χ i h = 1) {u : G} (hu : u ∈ X i) :
    h.val * u * h.val⁻¹ = u := by
  obtain ⟨a,rfl⟩ := (w.mem i u).mp hu
  rw [w.scale,hh,Units.val_one,one_mul]

theorem fixes_one_iff (i : I) (h : H) :
    h.val * w.x i 1 * h.val⁻¹ = w.x i 1 ↔ w.χ i h = 1 := by
  rw [w.scale,mul_one,(w.inj i).eq_iff]
  exact ⟨fun he => Units.ext he,fun he => by rw [he,Units.val_one]⟩

theorem Separated.injective {w : RootWeights H X F} (hs : w.Separated) :
    Function.Injective X := by
  intro i j he
  by_contra hij
  obtain ⟨h,hi,hj⟩ := hs i j hij
  exact hj ((w.fixes_one_iff j h).mp (w.fixes i h hi (he.symm ▸ w.x_mem j 1)))

/-- Equivariant coordinates detecting the individual root subgroups.
Only the fiber at zero and the coordinate axes require recognition. -/
structure Coordinates (U : Subgroup G) where
  get : U → ∀ i, F i
  zero : ∀ u, (∀ i, get u i = 0) → u = 1
  le : ∀ i, X i ≤ U
  line : ∀ i (u : U), u.val ∈ X i ↔ ∀ j, j ≠ i → get u j = 0
  scale : ∀ (h : H) (u v : U), h.val * u.val * h.val⁻¹ = v.val →
    ∀ i, get v i = (w.χ i h).val * get u i

end RootWeights

end GI.Geck.Bruhat
