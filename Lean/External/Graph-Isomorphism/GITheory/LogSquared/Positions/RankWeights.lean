module

public import GITheory.LogSquared.Positions.RankLayer
public import GITheory.Group.Linear.Direct

@[expose] public section

/-!
# Distinct commutator characters inside a multiplicity algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankWeights
open scoped commutatorElement
variable {G R D : Type} [Group G] [Ring R] [Field D] [Algebra D R]
    (φ : G →* R)

def weight (D : Type) [Field D] [Algebra D R] (g : G) : Submodule D R where
  carrier := {x | ∀ a, φ a * x * φ a⁻¹ = φ ⁅a,g⁆ * x}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro x y hx hy a
    rw [mul_add,add_mul,hx,hy,mul_add]
  smul_mem' := by
    intro b x hx a
    rw [mul_smul_comm,smul_mul_assoc,hx,mul_smul_comm]

theorem member : ∀ g, φ g ∈ weight φ D g := by
  intro g a
  rw [← map_mul,← map_mul,← map_mul,commutatorElement_def,inv_mul_cancel_right]

theorem preserve (g : G) {x : R} (hx : x ∈ weight φ D g)
    (z : G) (hz : z ∈ center G) : φ z * x ∈ weight φ D g := by
  intro a
  have he (y : G) : φ y * φ z = φ z * φ y := by
    rw [← map_mul,← map_mul,mem_center_iff.mp hz]
  rw [← mul_assoc,he,mul_assoc,mul_assoc,← mul_assoc (φ a),hx,
    ← mul_assoc (φ ⁅a,g⁆),he ⁅a,g⁆,mul_assoc]

def compare (D : Type) [Field D] [Algebra D R] (a z : G) : Module.End D R where
  toFun x := φ a * x * φ a⁻¹ - φ z * x
  map_add' x y := by rw [mul_add,add_mul,mul_add,add_sub_add_comm]
  map_smul' b x := by
    change _ = b • _
    rw [mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_sub]

variable {I : Type} (g : I → G)
    (hz : ∀ (a : G) i, ⁅a,g i⁆ ∈ center G)
    (hd : ∀ i j, i ≠ j → ∃ a : G, ⁅a,g i⁆ ≠ ⁅a,g j⁆)
    (hu : ∀ u v, u ∈ center G → v ∈ center G → u ≠ v →
      ∀ x : R, φ u * x = φ v * x → x = 0)
include hz hd hu

theorem independent [Nontrivial R] : LinearIndependent D (fun i => φ (g i)) := by
  apply linearIndependent_iff'.mpr
  intro s b he i hi
  have sep (j k : I) (hne : j ≠ k) :
      ∃ f : Module.End D R,
        (∀ l, ∀ x ∈ weight φ D (g l), f x ∈ weight φ D (g l)) ∧
        (∀ x ∈ weight φ D (g k), f x = 0) ∧ (∀ x ∈ weight φ D (g j), f x = 0 → x = 0) := by
    obtain ⟨a,ha⟩ := hd j k hne
    refine ⟨compare φ D a ⁅a,g k⁆,?_,?_,?_⟩
    · intro l x hx
      change φ a * x * φ a⁻¹ - _ ∈ _
      rw [hx a]
      exact Submodule.sub_mem _ (preserve φ _ hx _ (hz a l)) (preserve φ _ hx _ (hz a k))
    · intro x hx
      exact sub_eq_zero.mpr (hx a)
    intro x hx he
    exact hu _ _ (hz a j) (hz a k) ha x ((hx a).symm.trans (sub_eq_zero.mp he))
  have hx := Linear.independent_of_separation (fun l => weight φ D (g l)) sep s
    (fun l => b l • φ (g l)) (fun l => Submodule.smul_mem _ _ (member φ _)) he i hi
  exact (smul_eq_zero.mp hx).resolve_right ((Group.isUnit (g i)).map φ).ne_zero

end RankWeights

end GI.LogSquared.Positions
end

