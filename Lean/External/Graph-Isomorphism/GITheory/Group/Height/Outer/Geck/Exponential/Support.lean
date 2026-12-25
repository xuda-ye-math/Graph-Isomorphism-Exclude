module

public import GITheory.Group.Height.Outer.Geck.Exponential.Inverse

@[expose] public section

/-!
# Groups defined by allowed positive shifts

When a set of shifts is closed under addition, multiplication cannot
produce an entry outside the set. For inversion, a forbidden nonzero
entry of minimal row height would force a forbidden entry in a lower
row of the same column. This works over an arbitrary field.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K] [Fintype ι] {C D : Set M} {g h : Rep b K}

def Supported (C : Set M) (g : Rep b K) : Prop :=
  ∀ i j, (matrix g - 1) i j ≠ 0 → weight b i - weight b j ∈ C

theorem Supported.mono (hg : Supported C g) (hcd : C ⊆ D) : Supported D g :=
  fun i j hn => hcd (hg i j hn)

theorem Supported.one : Supported C (1 : Rep b K) := by
  intro i j hn
  exact (hn (by rw [matrix_one,sub_self,Matrix.zero_apply])).elim

theorem Supported.mul (hg : Supported C g) (hh : Supported C h)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C) : Supported C (g*h) := by
  let X := matrix g - 1
  let Y := matrix h - 1
  have he : matrix (g*h) - 1 = X * Y + X + Y := by
    dsimp only [X,Y]
    rw [matrix_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  intro i j hij
  by_cases hx : X i j = 0
  · by_cases hy : Y i j = 0
    · rw [he,Matrix.add_apply,Matrix.add_apply,hx,hy,add_zero,add_zero,Matrix.mul_apply] at hij
      obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hk
      have hs := hc _ (hg i k ha) _ (hh k j hb)
      rwa [sub_add_sub_cancel] at hs
    exact hh i j hy
  exact hg i j hx

theorem Supported.inv (hg : Supported C g) (hc : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    (hp : ∀ x ∈ C, 0 < height b x) : Supported C (g⁻¹) := by
  let X := matrix g - 1
  let Y := matrix (g⁻¹) - 1
  have he : X * Y + X + Y = 0 := by
    dsimp only [X,Y]
    rw [sub_mul,mul_sub,mul_one,one_mul,← matrix_mul,mul_inv_cancel,matrix_one]
    abel
  have hs (i : Index b) : weight b i ∈ P.rootSpan ℤ := by
    cases i with
    | inl => exact Submodule.zero_mem _
    | inr r => exact root_span P r
  intro i j hij
  by_contra hbad
  let t := Finset.univ.filter (fun k => Y k j ≠ 0 ∧ weight b k - weight b j ∉ C)
  have hi : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hbad⟩
  obtain ⟨r,hr,hm⟩ := Finset.exists_min_image t (fun k => height b (weight b k)) ⟨i,hi⟩
  obtain ⟨hy,hn⟩ := (Finset.mem_filter.mp hr).2
  have hx : X r j = 0 := by
    by_contra hz
    exact hn (hg r j hz)
  have hz : (X*Y) r j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_contra hk
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hk
    have h₁ := hg r k ha
    have h₂ : weight b k - weight b j ∉ C := by
      intro h
      exact hn (by simpa only [sub_add_sub_cancel] using hc _ h₁ _ h)
    have h₃ := hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,h₂⟩)
    have h₄ := hp _ h₁
    rw [height_sub b (hs r) (hs k)] at h₄
    omega
  have he' := congrArg (fun A : Mat b K => A r j) he
  simp only [Matrix.add_apply,Matrix.zero_apply,hz,hx,zero_add] at he'
  exact hy he'

def positiveMatrix (b : P.Base) (K : Type*) [Field K] (C : Set M)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C) (hp : ∀ x ∈ C, 0 < height b x) :
    Subgroup (Rep b K) where
  carrier := {g | Supported C g}
  one_mem' := Supported.one
  mul_mem' hg hh := Supported.mul hg hh hc
  inv_mem' hg := Supported.inv hg hc hp

theorem mem_positiveMatrix (hc : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    (hp : ∀ x ∈ C, 0 < height b x) :
    g ∈ positiveMatrix b K C hc hp ↔ Supported C g := Iff.rfl

end GI.Geck.Bruhat
