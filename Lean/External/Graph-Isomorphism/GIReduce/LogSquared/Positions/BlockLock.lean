module

public import GIReduce.LogSquared.Positions.BlockTransport

@[expose] public section

/-!
# The complete center stabilizer and its transporter cosets
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]
variable (D : Centers F H I) (i j : I)

def lock : Subgroup H where
  carrier := {g | ∃ h : D.W.act i g = i, D.arrow i i g h = AlgEquiv.refl}
  one_mem' := ⟨D.W.act_one i,D.one i⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨ha,he⟩ := hg
    obtain ⟨hb,hf⟩ := hh
    exact ⟨_,(D.compose i i i g h ha hb).trans (by rw [he,hf]; rfl)⟩
  inv_mem' {g} hg := by
    obtain ⟨ha,he⟩ := hg
    exact ⟨_,(arrow_inverse D i i g ha).trans (by rw [he]; rfl)⟩

variable [DecidableEq I]

theorem arrow_coset {t : H} (ht : D.W.act i t = j) (g : H) :
    readArrow D i j g = readArrow D i j t ↔ g ∈ RightSet (lock D i) t := by
  rw [(read_eq D i j t _).mpr ⟨ht,rfl⟩,read_eq,mem_rightSet]
  constructor
  · rintro ⟨hg,he⟩
    refine ⟨_,(D.compose i j i g t⁻¹ hg ((D.W.act_eq_iff i j t).mp ht)).trans ?_⟩
    rw [he,arrow_inverse]
    ext x
    exact AlgEquiv.symm_apply_apply _ _
  · intro hl
    obtain ⟨hf,he⟩ := hl
    have hh := D.compose i i j (g*t⁻¹) t hf ht
    simp only [inv_mul_cancel_right,he] at hh
    exact ⟨_,hh⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

