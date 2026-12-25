module

public import GITheory.Auxiliary.SingleExponential.Operators.Escape
public import GIReduce.Algebra.Finite.Centralizer

@[expose] public section

/-!
# Corner and intertwiner trials by linear elimination

Project the supplied basis onto a corner and cut those rows by the
intertwining equations. The calculation may use a smaller scalar field
than the algebra action. In particular it works over prime coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open Module GI.FiniteAlgebra

variable {K F A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (b : Basis (Fin n) K A) (e : Label A)

def cornerRows := ((List.finRange n).map b).map (LinearMap.mulRight K e.val)

theorem corner_span : rowSpan K (cornerRows b e) = slab e K := by
  rw [cornerRows,rowSpan_map,rowSpan_basis]
  ext x
  rw [mem_slab,Submodule.mem_map]
  constructor
  · rintro ⟨z,_,rfl⟩
    change z * e.val * e.val = z * e.val
    rw [mul_assoc,e.property.1.eq]
  exact fun h => ⟨x,Submodule.mem_top,h⟩

variable (f : A →ₗ[K] A)

def checks : List (A →ₗ[K] K) :=
  ((List.finRange n) ×ˢ (List.finRange n)).map fun z =>
    (b.coord z.2).comp (LinearMap.mulLeft K (f (b z.1)) - LinearMap.mulRight K (b z.1))

theorem checks_exact (x : A) :
    (∀ c ∈ checks b f, c x = 0) ↔ ∀ y, f y * x = x * y := by
  constructor
  · intro h
    have eq : (LinearMap.mulRight K x).comp f = LinearMap.mulLeft K x := by
      apply b.ext
      intro i
      apply sub_eq_zero.mp
      apply b.ext_elem
      intro j
      rw [map_zero,Finsupp.zero_apply]
      exact h _ (List.mem_map.mpr ⟨(i,j),by simp,rfl⟩)
    exact fun y => LinearMap.congr_fun eq y
  intro h c hc
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hc
  change b.coord j (f (b i) * x - x * b i) = 0
  rw [h,sub_self,map_zero]

variable [DecidableEq K]

def twistedRows :=
  kernelRows (cornerRows b e) ((checks b f).map fun t : A →ₗ[K] K => ⇑t)

theorem twisted_iff (x : A) :
    x ∈ rowSpan K (twistedRows b e f) ↔ x * e.val = x ∧ ∀ y, f y * x = x * y := by
  have h (t : A → K) (ht : t ∈ (checks b f).map fun c : A →ₗ[K] K => ⇑c) :
      LinearOnSpace ⊤ t := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    exact linearOnSpace_of_linearMap _ _
  rw [twistedRows,kernelRows_correct h le_top,corner_span,mem_slab,← checks_exact b]
  simp only [List.forall_mem_map]

variable [Field F] [Algebra K F] [Algebra F A] [IsScalarTower K F A]

omit [DecidableEq K] in
theorem corner_span_restrict :
    rowSpan K (cornerRows b e) = (slab e F).restrictScalars K := by
  rw [corner_span]
  ext x
  exact (mem_slab e x).trans (mem_slab e x).symm

theorem twisted_span {G : Type} [Group G] (ρ : G →* A ≃ₐ[F] A) (g : G) :
    rowSpan K (twistedRows b e ((ρ g).toLinearMap.restrictScalars K)) =
      (slab e F ⊓ inter ρ g).restrictScalars K := by
  ext x
  rw [twisted_iff]
  exact and_congr (mem_slab e x).symm Iff.rfl

end GI.Auxiliary.SingleExponential.Operators.Escape
