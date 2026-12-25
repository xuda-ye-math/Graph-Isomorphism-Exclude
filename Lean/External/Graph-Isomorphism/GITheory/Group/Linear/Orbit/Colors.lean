module

public import GITheory.Group.Linear.Orbit.Labels

@[expose] public section

/-!
# An orbit coloring whose parts span a direct sum

For an orbit vector y and a basis vector b, omitting b from the
basis detects whether the coefficient of b in y is nonzero. If each
such pair has the same color, the color of y determines a summand.
-/

namespace GI.Linear.Scan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Colors (H : Subgroup (V ≃ₗ[K] V)) (x : V) where
  L : Labels (orbit H x)
  S : Finset V
  subset : ∀ b ∈ S, b ∈ orbit H x
  indep : LinearIndepOn K id (S : Set V)
  spans : Submodule.span K (S : Set V) = ⊤
  link : ∀ y ∈ orbit H x, ∀ b ∈ S, y ∉ Submodule.span K ((S : Set V) \ {b}) →
    L.number y = L.number b
  stable : ∀ g : H, ∀ y ∈ orbit H x, ∀ z ∈ orbit H x, L.number y = L.number z →
    L.number (g.val y) = L.number (g.val z)
  fixed : ∀ T : V →ₗ[K] V, (∀ y ∈ orbit H x, T y = 0 ∨ T y = y) → T x = x →
    ∀ b ∈ S, L.number b = L.number x → T b = b

namespace Colors

variable {H : Subgroup (V ≃ₗ[K] V)} {x : V} (C : Colors H x)

def part (i : Fin C.L.n) : Finset V := C.S.filter fun y => C.L.number y = i

def space (i : Fin C.L.n) : Submodule K V := Submodule.span K (C.part i : Set V)

noncomputable def basis : Module.Basis C.S K V :=
  Module.Basis.mk (v := (Subtype.val : C.S → V)) C.indep (by
    rw [show Set.range (Subtype.val : C.S → V) = (C.S : Set V) from Subtype.range_coe,C.spans])

theorem basis_val (b : C.S) : C.basis b = b.val := Module.Basis.mk_apply ..

theorem erased {y : V} {b : C.S} (hy : y ∈ Submodule.span K ((C.S : Set V) \ {b.val})) :
    C.basis.repr y b = 0 := by
  have hl : ((C.S : Set V) \ {b.val}) ⊆ C.basis '' {i | i ≠ b} := by
    intro z hz
    exact ⟨⟨z,hz.1⟩,fun he => hz.2 (congrArg Subtype.val he),C.basis_val _⟩
  by_contra hn
  exact C.basis.repr_support_subset_of_mem_span _ (Submodule.span_mono hl hy)
    (Finsupp.mem_support_iff.mpr hn) rfl

theorem contains {y : V} (hy : y ∈ orbit H x) : y ∈ C.space (C.L.number y) := by
  apply Submodule.span_mono _ (C.basis.mem_span_repr_support y)
  rintro _ ⟨b,hb,rfl⟩
  rw [C.basis_val]
  exact Finset.mem_filter.mpr ⟨b.property,(C.link y hy b.val b.property
    (fun he => Finsupp.mem_support_iff.mp hb (C.erased he))).symm⟩

theorem vanishes {i : Fin C.L.n} {y : V} (hy : y ∈ C.space i)
    (b : C.S) (hb : C.L.number b.val ≠ i) : C.basis.repr y b = 0 := by
  apply C.erased
  refine Submodule.span_mono ?_ hy
  intro z hz
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
  exact ⟨hm,fun h => hb ((congrArg C.L.number (Eq.symm h)).trans he)⟩

def add : (∀ i, C.space i) →ₗ[K] V where
  toFun y := ∑ i, (y i).val
  map_add' y z := by simp [Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum]

theorem onto : Function.Surjective C.add := by
  apply LinearMap.range_eq_top.mp
  rw [eq_top_iff,← C.spans]
  apply Submodule.span_le.mpr
  intro y hy
  let i := C.L.number y
  let z : C.space i := ⟨y,C.contains (C.subset y hy)⟩
  refine ⟨Pi.single i z,?_⟩
  change ∑ j, ((Pi.single i z : ∀ a, C.space a) j).val = y
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    rfl),Pi.single_eq_same]

theorem coord (y : ∀ i, C.space i) (b : C.S) :
    C.basis.repr (C.add y) b = C.basis.repr (y (C.L.number b.val)).val b := by
  change C.basis.coord b (∑ i, (y i).val) = _
  rw [map_sum,Finset.sum_eq_single_of_mem (C.L.number b.val) (Finset.mem_univ _) (by
    intro j _ hj
    exact C.vanishes (y j).property b (Ne.symm hj))]
  rfl

theorem inj : Function.Injective C.add := by
  intro y z he
  funext i
  apply Subtype.ext
  apply C.basis.ext_elem
  intro b
  by_cases hb : C.L.number b.val = i
  · subst i
    rw [← C.coord,← C.coord,he]
  rw [C.vanishes (y i).property b hb,C.vanishes (z i).property b hb]

end Colors
end GI.Linear.Scan
