module

public import GIReduce.LogSquared.Positions.TreeDualSocleCut

@[expose] public section

/-!
# Pull the large components back through the radical quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.Abelian.Heavy
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)] (b : ℕ)

def zeroSmall : Subgroup (∀ i, simpleType P i) :=
  ⨅ i : discard P b, (Pi.evalMonoidHom (simpleType P) i.val).ker

theorem zeroSmall_image :
    (zeroSmall P b).map (Upper.system P).product = upperPart P b := by
  classical
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    intro x hx
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    by_cases hi : i ∈ discard P b
    · have hz : x i = 1 := mem_iInf.mp hx ⟨i,hi⟩
      rw [hz,Pi.mulSingle_one]
      exact one_mem _
    rw [mem_comap,Movement.Blocks.single]
    exact (le_iSup (fun k : Kept P (discard P b) => (component P k.val).range)
      ⟨i,hi⟩) ⟨x i,rfl⟩
  · refine iSup_le fun i => ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨Pi.mulSingle i.val x,mem_iInf.mpr fun j => ?_,(Upper.system P).single i.val x⟩
    change Pi.mulSingle i.val x j.val = 1
    exact Pi.mulSingle_eq_of_ne (show j.val ≠ i.val from fun he => i.property (he ▸ j.property)) _

theorem pull_upper :
    Passive.retained q P (discard P b) = (upperPart P b).comap q := by
  rw [← zeroSmall_image]
  ext x
  constructor
  · intro hx
    have hl := retained_le q P _ hx
    have he := (retained_iff q P _ hl).mp hx
    exact ⟨axes q P ⟨x,hl⟩,mem_iInf.mpr fun i => congrFun he i,axes_agree q P _⟩
  · rintro ⟨z,hz,he⟩
    have hl : x ∈ layer q P := ⟨z,he⟩
    apply (retained_iff q P _ hl).mpr
    funext i
    change axes q P ⟨x,hl⟩ i.val = 1
    rw [show axes q P ⟨x,hl⟩ = z from Upper.faithful P ((axes_agree q P _).trans he.symm)]
    exact mem_iInf.mp hz i

theorem pull_normal : (Passive.retained q P (discard P b)).Normal := by
  rw [pull_upper]
  exact (upper_normal P b).comap q

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

