module

public import GITheory.Group.Simple.PointLifts
public import GITheory.Algebra.Finite.LinearAction

@[expose] public section

/-!
# Two subsets distinguish a set and two individual points
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Colors
variable {H X T : Type} [Group H] [Group T] (σ : RightAction H X)

def setwise (s : Set X) : Subgroup H where
  carrier := {g | ∀ z, σ.act z g ∈ s ↔ z ∈ s}
  one_mem' z := by rw [σ.act_one]
  mul_mem' := by
    intro a b ha hb z
    rw [σ.act_mul]
    exact (hb _).trans (ha _)
  inv_mem' := by
    intro g hg z
    exact (hg (σ.act z g⁻¹)).symm.trans (by rw [σ.inv_act])

theorem normalizes (s : Finset X) :
    setwise σ s ≤ Subgroup.normalizer (σ.atPoints s : Set H) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg a ha
  apply (σ.mem_atPoints s _).mpr
  intro z hz
  have he := (σ.mem_atPoints s _).mp ha (σ.act z g) ((hg z).mpr hz)
  rw [σ.act_mul,σ.act_mul,he,σ.act_inv]

/-- The two singleton cells may coincide and either point may belong to s. -/
theorem encode (s : Set X) (x y : X) :
    ∃ a b : Set X, setwise σ a ⊓ setwise σ b ≤
      setwise σ s ⊓ σ.stabilizer x ⊓ σ.stabilizer y := by
  let a := {z | z = x ∨ z = y}
  let b := {z | z = x ∨ (z ≠ y ∧ z ∈ s)}
  refine ⟨a,b,?_⟩
  intro g hg
  have ha (z : X) : σ.act z g = x ∨ σ.act z g = y ↔ z = x ∨ z = y := hg.1 z
  have hb (z : X) : σ.act z g = x ∨ (σ.act z g ≠ y ∧ σ.act z g ∈ s) ↔
      z = x ∨ (z ≠ y ∧ z ∈ s) := hg.2 z
  have hx : σ.act x g = x := by have := ha x; have := hb x; grind
  have hy : σ.act y g = y := by have := ha y; have := hb y; grind
  refine ⟨⟨?_,hx⟩,hy⟩
  intro z
  have := ha z
  have := hb z
  grind

end Colors

end GI.LogSquared.Positions
end

