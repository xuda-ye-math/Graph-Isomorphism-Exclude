module

public import GIReduce.LogSquared.Positions.TreePassiveLabels

@[expose] public section

/-!
# Centrality on the subgroup supported by a single covering batch
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

variable (h : Labels A π f) (B : Finset I) (H : Subgroup S)

abbrev lock := (supported π f B).comap H.subtype

include h in
theorem central : (Focus.names A (H.subtype.comp (lock π f B H).subtype) B).Central := by
  intro z hz
  obtain ⟨hp,ho⟩ := (supported_iff π f B z.val.val).mp z.property
  have hc : ∀ i, f i z.val.val ∈ center (T i) := by
    intro i
    by_cases hi : i ∈ B
    · exact h.central i _ (hz ⟨i,hi⟩)
    rw [ho i hi]
    exact one_mem _
  apply mem_center_iff.mpr
  intro y
  apply Subtype.ext
  apply Subtype.ext
  change y.val.val*z.val.val = z.val.val*y.val.val
  apply mul_inv_eq_one.mp
  apply h.detect
  · rw [map_mul,map_inv,map_mul,map_mul,hp,one_mul,mul_one,mul_inv_cancel]
  intro i
  rw [map_mul,map_inv,map_mul,map_mul,mem_center_iff.mp (hc i) (f i y.val.val),mul_inv_cancel]

variable (P : Subgroup S) (hP : P ≤ H) (hB : P ≤ supported π f B)

def inside : P →* lock π f B H :=
  (Subgroup.inclusion hP).codRestrict _ (fun g => hB g.property)

theorem inside_range :
    ((H.subtype.comp (lock π f B H).subtype).comp (inside π f B H P hP hB)).range = P :=
  P.subtype_range

end Passive

end Mixed
end GI.LogSquared.Positions
end

