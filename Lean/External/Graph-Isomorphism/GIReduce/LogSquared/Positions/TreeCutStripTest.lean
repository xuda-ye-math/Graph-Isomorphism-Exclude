module

public import GIReduce.LogSquared.Positions.TreeCutStrip

@[expose] public section

/-!
# Separate the invertible column correction from the unconstrained columns
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
open Blocks.Sections
variable (A : Strip F G V W) (ha : Coherent A)
    (x y : R →ₗ[F] V) (b t : W →ₗ[F] V)

def leading (g : G) := (A.left.act g).toLinearMap.comp x

def stripLabels := {g : G | ∃ (a : (End F R)ˣ) (d : W →ₗ[F] R),
  (leading A x g).comp a.val = y ∧ runStrip A b g + (leading A x g).comp d = t}

theorem leading_range (g : G) :
    (leading A x g).range = A.left.subspaces.act x.range g :=
  LinearMap.range_comp _ _

theorem strip_test [FiniteDimensional F R] (g : G) :
    g ∈ stripLabels A x y b t ↔
    g ∈ labels (coverOf A.left) x.range y.range ∧
    t - runStrip A b g ∈ freeSpace W y.range := by
  have e : g ∈ labels (coverOf A.left) x.range y.range ↔
      (leading A x g).range = y.range := by rw [leading_range]; rfl
  rw [e]
  constructor
  · rintro ⟨a,d,h₁,h₂⟩
    have he := (columns_equal (leading A x g) y).mp ⟨a,h₁⟩
    refine ⟨he,?_⟩
    rw [← he,free_factor]
    exact ⟨d,eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h₂)⟩
  rintro ⟨he,h⟩
  rw [← he,free_factor] at h
  obtain ⟨d,hd⟩ := h
  obtain ⟨a,ha'⟩ := (columns_equal _ _).mpr he
  exact ⟨a,d,ha',by rw [hd,add_sub_cancel]⟩

theorem free_map (S : Submodule F V) (g : G) {m : W →ₗ[F] V} (h : m ∈ freeSpace W S) :
    trailing A g m ∈ freeSpace W (A.left.subspaces.act S g) := by
  rw [free_iff] at h ⊢
  exact fun w => ⟨_,h (A.right g w),rfl⟩

include ha in
theorem free_map_iff (S : Submodule F V) (g : G) (m : W →ₗ[F] V) :
    trailing A g m ∈ freeSpace W (A.left.subspaces.act S g) ↔ m ∈ freeSpace W S := by
  refine ⟨fun h => ?_,free_map A S g⟩
  have he := free_map A _ g⁻¹ h
  have hi : trailing A g⁻¹ (trailing A g m) = m :=
    (stripLinear A ha).vectors.act_inv m g
  rwa [hi,A.left.subspaces.act_inv] at he

end Cut

end Mixed
end GI.LogSquared.Positions
end

