module

public import GITheory.Group.Height.Outer.Geck.Torus.Basic
public import GITheory.Group.Chevalley.Root

@[expose] public section

/-!
# Characterizing a root by torus fixed points

A nonzero coordinate forces the torus stabilizer of an element into
the kernel of the corresponding character. Pairwise incomparable
kernels therefore recover each root subgroup as a fixed-point set.
-/

namespace GI.Geck.Bruhat.RootWeights

variable {G I : Type*} [Group G] {H U : Subgroup G} {X : I → Subgroup G}
    {F : I → Type*} [∀ i, Field (F i)] {w : RootWeights H X F}

namespace Coordinates

variable (c : w.Coordinates U)

include c

theorem exists_ne_zero {u : U} (hu : u ≠ 1) : ∃ i, c.get u i ≠ 0 := by
  by_contra! h
  exact hu (c.zero u h)

theorem stabilizer {u : U} {i : I} (hi : c.get u i ≠ 0)
    (h : H) (hh : h.val * u.val * h.val⁻¹ = u.val) : w.χ i h = 1 := by
  have he := c.scale h u u hh i
  exact Units.ext (mul_right_cancel₀ hi (he.symm.trans (one_mul _).symm))

theorem fixed_iff (hs : w.Separated) (i : I) {u : G} (hu : u ∈ U) :
    u ∈ X i ↔ ∀ h : H, w.χ i h = 1 → h.val * u * h.val⁻¹ = u := by
  refine ⟨fun hm h hh => w.fixes i h hh hm,fun hf => ?_⟩
  apply (c.line i ⟨u,hu⟩).mpr
  intro j hj
  obtain ⟨h,hi,hj'⟩ := hs i j hj.symm
  by_contra hn
  exact hj' (c.stabilizer hn h (hf h hi))

theorem centralizer (hn : ∀ i, ∃ h, w.χ i h ≠ 1)
    (u : G) (hu : u ∈ U) (hc : ∀ h ∈ H, h*u = u*h) : u = 1 := by
  apply congrArg (fun x : U => x.val) (a₁ := ⟨u,hu⟩) (a₂ := 1)
  apply c.zero
  intro i
  obtain ⟨h,hh⟩ := hn i
  by_contra hi
  exact hh (c.stabilizer hi h (mul_inv_eq_iff_eq_mul.mpr (hc h.val h.property)))

theorem centralizer_of_squares [∀ i, Finite (F i)] (hs : w.Squares)
    (hq : ∀ i, 4 ≤ Nat.card (F i)) (u : G) (hu : u ∈ U)
    (hc : ∀ h ∈ H, h*u = u*h) : u = 1 := by
  refine c.centralizer (fun i => ?_) u hu hc
  obtain ⟨a,ha⟩ := Chevalley.Root.sq_ne (hq i)
  obtain ⟨h,hh⟩ := hs i a
  refine ⟨h,fun he => ha ?_⟩
  rw [← Units.val_pow_eq_pow_val,← hh,he,Units.val_one]

end Coordinates

end GI.Geck.Bruhat.RootWeights
