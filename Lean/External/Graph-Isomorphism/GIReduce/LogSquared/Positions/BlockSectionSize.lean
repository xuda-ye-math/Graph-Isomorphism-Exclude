module

public import GIReduce.LogSquared.Positions.BlockDescend

@[expose] public section

/-!
# The actual section space is finite and fits both dimension bounds
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable (k : Type) [Field k] [Module k Z] [Algebra k A] [IsScalarTower k A Z]
    [FiniteDimensional k Z] (h : C ≤ B)

abbrev Differences (h : C ≤ B) := (Z ⧸ B) →ₗ[A] (project h).ker

theorem generator (hx : X ⊔ B = ⊤) {x : Z} (hc : X = Submodule.span A {x}) :
    ∀ v : Z ⧸ B, ∃ a : A, a • B.mkQ x = v := by
  intro v
  have hv : v ∈ X.map B.mkQ := by
    rw [(Submodule.map_mkQ_eq_top B X).mpr ((sup_comm B X).trans hx)]
    exact Submodule.mem_top
  obtain ⟨y,hy,rfl⟩ := hv
  change y ∈ X at hy
  rw [hc, Submodule.mem_span_singleton] at hy
  obtain ⟨a,rfl⟩ := hy
  exact ⟨a,(map_smul B.mkQ a x).symm⟩

def height (h : C ≤ B) : ℕ := finrank k (Differences h)

theorem differences_finite (v : Z ⧸ B) (hv : ∀ y, ∃ a : A, a • v = y) :
    Module.Finite k (Differences h) := by
  let _ : Module.Finite k (project h).ker :=
    inferInstanceAs (Module.Finite k ((project h).ker.restrictScalars k))
  exact Module.Finite.of_injective
    (show Differences h →ₗ[k] (project h).ker from LinearMap.applyₗ' k v) (inject_eval v hv)

theorem height_le (v : Z ⧸ B) (hv : ∀ y, ∃ a : A, a • v = y) :
    height k h ≤ finrank k B ∧ (0 < height k h → finrank k B < finrank k Z) := by
  let _ : Module.Finite k (project h).ker :=
    inferInstanceAs (Module.Finite k ((project h).ker.restrictScalars k))
  constructor
  · refine (section_bound k v hv).trans ?_
    rw [project_kernel]
    change finrank k ((B.map C.mkQ).restrictScalars k) ≤ _
    rw [Submodule.restrictScalars_map]
    exact Submodule.finrank_map_le _ _
  · intro he
    have hp : 0 < finrank k (Z ⧸ B) := section_room k he
    have hh : finrank k (Z ⧸ B) + finrank k B = finrank k Z :=
      (B.restrictScalars k).finrank_quotient_add_finrank
    omega

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

