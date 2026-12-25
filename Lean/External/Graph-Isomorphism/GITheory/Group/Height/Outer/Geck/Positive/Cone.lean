module

public import GITheory.Group.Geck.Longest

@[expose] public section

/-!
# Integral root coordinates and the positive cone

The ambient weight lattice need not have the simple roots as a basis.
We extend coordinates and height by zero off the root lattice, and
use their additivity only on that lattice.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {x y : M}

/-- The additive monoid of nonnegative sums of simple roots. -/
def rootCone (b : P.Base) : AddSubmonoid M :=
  AddSubmonoid.closure (P.root '' b.support)

theorem simple_mem (i : b.support) : P.root i ∈ rootCone b :=
  AddSubmonoid.subset_closure ⟨i, i.property, rfl⟩

theorem root_span (P : RootPairing ι ℤ M N) (i : ι) : P.root i ∈ P.rootSpan ℤ :=
  (P.rootSpanMem ℤ i).property

theorem cone_span (hx : x ∈ rootCone b) : x ∈ P.rootSpan ℤ := by
  refine AddSubmonoid.closure_induction ?_ (Submodule.zero_mem _) ?_ hx
  · rintro _ ⟨i, _, rfl⟩
    exact root_span P i
  · exact fun _ _ _ _ => Submodule.add_mem _

open Classical in
/-- Simple-root coordinates, extended by zero outside the root lattice. -/
def coord (b : P.Base) (x : M) : b.support →₀ ℤ :=
  if h : x ∈ P.rootSpan ℤ then b.toWeightBasisInt.repr ⟨x, h⟩ else 0

theorem coord_eq (b : P.Base) (hx : x ∈ P.rootSpan ℤ) :
    coord b x = b.toWeightBasisInt.repr ⟨x, hx⟩ := by
  simp [coord, hx]

@[simp] theorem coord_zero (b : P.Base) : coord b 0 = 0 := by
  rw [coord_eq b (Submodule.zero_mem _)]
  exact map_zero b.toWeightBasisInt.repr

theorem coord_add (b : P.Base) (hx : x ∈ P.rootSpan ℤ) (hy : y ∈ P.rootSpan ℤ) :
    coord b (x + y) = coord b x + coord b y := by
  rw [coord_eq b (Submodule.add_mem _ hx hy), coord_eq b hx, coord_eq b hy]
  exact map_add b.toWeightBasisInt.repr ⟨x, hx⟩ ⟨y, hy⟩

theorem coord_zsmul (b : P.Base) (hx : x ∈ P.rootSpan ℤ) (n : ℤ) :
    coord b (n • x) = n • coord b x := by
  rw [coord_eq b (Submodule.smul_mem _ n hx), coord_eq b hx]
  exact map_smul b.toWeightBasisInt.repr n ⟨x, hx⟩

@[simp] theorem coord_simple (i : b.support) : coord b (P.root i) = Finsupp.single i 1 := by
  rw [coord_eq b (root_span P i)]
  have h : (⟨P.root i, root_span P i⟩ : P.rootSpan ℤ) = b.toWeightBasisInt i :=
    Subtype.ext (b.coe_toWeightBasisInt_apply i).symm
  rw [h, Module.Basis.repr_self]

theorem sum_coord (b : P.Base) (hx : x ∈ P.rootSpan ℤ) :
    ∑ i : b.support, coord b x i • P.root i = x := by
  have h := congrArg (P.rootSpan ℤ).subtype (b.toWeightBasisInt.sum_repr ⟨x, hx⟩)
  simpa only [map_sum, map_smul, Submodule.subtype_apply, Base.coe_toWeightBasisInt_apply,
    coord_eq b hx] using h

theorem coord_ext (hx : x ∈ P.rootSpan ℤ) (hy : y ∈ P.rootSpan ℤ)
    (h : ∀ i, coord b x i = coord b y i) : x = y := by
  calc
    x = ∑ i : b.support, coord b x i • P.root i := (sum_coord b hx).symm
    _ = ∑ i : b.support, coord b y i • P.root i := by simp_rw [h]
    _ = y := sum_coord b hy

theorem coord_nonneg (hx : x ∈ rootCone b) (i : b.support) : 0 ≤ coord b x i := by
  classical
  refine AddSubmonoid.closure_induction ?_ (by simp) ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    rw [coord_simple (⟨j, hj⟩ : b.support), Finsupp.single_apply]
    split <;> simp
  · intro u v hu hv hu' hv'
    rw [coord_add b (cone_span hu) (cone_span hv), Finsupp.add_apply]
    exact add_nonneg hu' hv'

theorem mem_cone_iff (b : P.Base) (hx : x ∈ P.rootSpan ℤ) :
    x ∈ rootCone b ↔ ∀ i, 0 ≤ coord b x i := by
  refine ⟨coord_nonneg, fun h => ?_⟩
  apply (sum_coord b hx) ▸ (show ∑ i : b.support, coord b x i • P.root i ∈ rootCone b from ?_)
  refine AddSubmonoid.sum_mem _ fun i _ => ?_
  rw [← Int.toNat_of_nonneg (h i), Nat.cast_smul_eq_nsmul]
  exact (rootCone b).nsmul_mem (simple_mem i) _

/-- Sum of the integral simple-root coordinates. -/
def height (b : P.Base) (x : M) : ℤ := ∑ i : b.support, coord b x i

@[simp] theorem height_zero (b : P.Base) : height b 0 = 0 := by simp [height]

theorem height_add (b : P.Base) (hx : x ∈ P.rootSpan ℤ) (hy : y ∈ P.rootSpan ℤ) :
    height b (x + y) = height b x + height b y := by
  simp only [height, coord_add b hx hy, Finsupp.add_apply, Finset.sum_add_distrib]

theorem height_zsmul (b : P.Base) (hx : x ∈ P.rootSpan ℤ) (n : ℤ) :
    height b (n • x) = n * height b x := by
  simp only [height, coord_zsmul b hx n, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem height_nsmul (b : P.Base) (hx : x ∈ P.rootSpan ℤ) (n : ℕ) :
    height b (n • x) = n * height b x := by
  simpa using height_zsmul b hx n

theorem height_neg (b : P.Base) (hx : x ∈ P.rootSpan ℤ) : height b (-x) = -height b x := by
  simpa using height_zsmul b hx (-1)

theorem height_sub (b : P.Base) (hx : x ∈ P.rootSpan ℤ) (hy : y ∈ P.rootSpan ℤ) :
    height b (x - y) = height b x - height b y := by
  rw [sub_eq_add_neg, height_add b hx (Submodule.neg_mem _ hy), height_neg b hy, sub_eq_add_neg]

@[simp] theorem height_root (b : P.Base) (i : ι) : height b (P.root i) = b.height i := by
  classical
  let f : ι → ℤ := fun j => if h : j ∈ b.support then coord b (P.root i) ⟨j, h⟩ else 0
  have he : P.root i = ∑ j ∈ b.support, f j • P.root j := by
    rw [b.support.sum_subtype (p := (· ∈ b.support)) (by simp) (F := inferInstance)]
    simpa [f] using (sum_coord b (root_span P i)).symm
  rw [Base.height_eq_sum he, b.support.sum_subtype (p := (· ∈ b.support)) (by simp)
    (F := inferInstance)]
  simp [height, f]

theorem height_simple (i : b.support) : height b (P.root i) = 1 := by
  rw [height_root, Base.height_one_of_mem_support i.property]

theorem height_nonneg (hx : x ∈ rootCone b) : 0 ≤ height b x :=
  Finset.sum_nonneg fun i _ => coord_nonneg hx i

theorem height_pos (hx : x ∈ rootCone b) (h : x ≠ 0) : 0 < height b x := by
  refine (height_nonneg hx).lt_of_ne fun he => h ?_
  have hc := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (fun i _ => coord_nonneg hx i)).mp he.symm
  apply coord_ext (b := b) (cone_span hx) (Submodule.zero_mem _)
  intro i
  simpa using hc i (Finset.mem_univ i)

theorem cone_antisymm (hx : x ∈ rootCone b) (hn : -x ∈ rootCone b) : x = 0 := by
  by_contra h
  have hpos := height_pos hx h
  have hn' := height_nonneg hn
  rw [height_neg b (cone_span hx)] at hn'
  omega

end GI.Geck.Bruhat

end
