module

public import GITheory.Group.Height.Outer.PSU.Basic

@[expose] public section

/-!
# Coordinates at an isotropic point

In the stabilizer of the last coordinate line, the first coordinate
scales by a nonzero scalar. The middle coordinates of a point in the
perpendicular hyperplane depend only on its middle coordinates.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

noncomputable section

variable {F ι : Type*} [Field F]

abbrev e (ι F : Type*) [Field F] : V ι F := (0, 0, 1)
abbrev f (ι F : Type*) [Field F] : V ι F := (1, 0, 0)
abbrev mid (x : ι → F) : V ι F := (0, x, 0)

theorem decompose (v : V ι F) :
    v = v.1 • f ι F + mid v.2.1 + v.2.2 • e ι F := by
  ext <;> simp [f, mid, e]

theorem e_ne : e ι F ≠ 0 := fun h => one_ne_zero (congrArg (fun x => x.2.2) h)

variable [StarRing F] [Fintype ι]

theorem inv_apply (g : SU ι F) (v : V ι F) : g⁻¹.val (g.val v) = v :=
  g.val.symm_apply_apply v

theorem apply_inv (g : SU ι F) (v : V ι F) : g.val (g⁻¹.val v) = v :=
  g.val.apply_symm_apply v

def parabolic (ι F : Type*) [Field F] [StarRing F] [Fintype ι] : Subgroup (SU ι F) where
  carrier := {g | ∃ c : F, c ≠ 0 ∧ g.val (e ι F) = c • e ι F}
  one_mem' := ⟨1, one_ne_zero, (one_smul F _).symm⟩
  mul_mem' := by
    rintro g h ⟨a, ha, he⟩ ⟨b, hb, hf⟩
    exact ⟨b * a, mul_ne_zero hb ha, by rw [mul_apply, hf, map_smul, he, smul_smul]⟩
  inv_mem' := by
    rintro g ⟨a, ha, he⟩
    refine ⟨a⁻¹, inv_ne_zero ha, g.val.injective ?_⟩
    rw [apply_inv, map_smul, he, inv_smul_smul₀ ha]

def front (g : SU ι F) : F := (g.val (f ι F)).1

def back (g : SU ι F) : F := (g.val (e ι F)).2.2

theorem ray {g : SU ι F} (hg : g ∈ parabolic ι F) :
    g.val (e ι F) = back g • e ι F := by
  obtain ⟨c, _, hc⟩ := hg
  rw [back, hc]
  simp [e]

theorem back_ne {g : SU ι F} (hg : g ∈ parabolic ι F) : back g ≠ 0 := by
  obtain ⟨c, h, hc⟩ := hg
  rw [back, hc]
  simpa [e] using h

theorem pair {g : SU ι F} (hg : g ∈ parabolic ι F) (v : V ι F) :
    star (back g) * (g.val v).1 = v.1 := by
  have h := preserve g (e ι F) v
  rw [ray hg] at h
  simpa [form, e] using h

theorem dual {g : SU ι F} (hg : g ∈ parabolic ι F) :
    star (back g) * front g = 1 := pair hg (f ι F)

theorem front_ne {g : SU ι F} (hg : g ∈ parabolic ι F) : front g ≠ 0 :=
  right_ne_zero_of_mul_eq_one (dual hg)

theorem first {g : SU ι F} (hg : g ∈ parabolic ι F) (v : V ι F) :
    (g.val v).1 = front g * v.1 := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (dual hg))
  rw [pair hg, ← mul_assoc, dual hg, one_mul]

theorem front_mul {g : SU ι F} (hg : g ∈ parabolic ι F) (h : SU ι F) :
    front (g*h) = front g * front h := first hg (h.val (f ι F))

def middle (g : SU ι F) : (ι → F) →ₗ[F] (ι → F) where
  toFun x := (g.val (mid x)).2.1
  map_add' x y := by
    rw [show mid (x+y) = mid x + mid y by simp [mid], map_add]
    rfl
  map_smul' c x := by
    rw [show mid (c • x) = c • mid x by simp [mid], map_smul]
    rfl

theorem second {g : SU ι F} (hg : g ∈ parabolic ι F) (v : V ι F) :
    (g.val v).2.1 = v.1 • (g.val (f ι F)).2.1 + middle g v.2.1 := by
  conv_lhs => rw [decompose v]
  rw [map_add, map_add, map_smul, map_smul, ray hg]
  simp [middle, e]

theorem middle_mul {g h : SU ι F} (hg : g ∈ parabolic ι F) (hh : h ∈ parabolic ι F)
    (x : ι → F) : middle (g*h) x = middle g (middle h x) := by
  change (g.val (h.val (mid x))).2.1 = _
  rw [second hg, first hh]
  simp [middle, mid]

theorem B_middle {g : SU ι F} (hg : g ∈ parabolic ι F) (x y : ι → F) :
    B (middle g x) (middle g y) = B x y := by
  have h := preserve g (mid x) (mid y)
  change B (g.val (mid x)).2.1 (g.val (mid y)).2.1 = _
  simp only [form, first hg, mid, mul_zero, star_zero, zero_mul, zero_add] at h
  exact h

end
end GI.Height.OuterBudget.Unitary.Levi
