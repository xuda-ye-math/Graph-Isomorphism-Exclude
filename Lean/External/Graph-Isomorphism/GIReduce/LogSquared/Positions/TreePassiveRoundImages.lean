module

public import GIReduce.LogSquared.Positions.TreePassiveRoundResidual

@[expose] public section

/-!
# The actual images of the terminal lifts are perfect central extensions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source
variable {B I : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    (π : B →* ∀ i, T i) (hp : Surjective π) (m : ℕ) (i : I)
attribute [local instance] jointDefect_normal

def liftImage : Subgroup (residual π m) := (terminalAxis π m i).map (reduceAxes π m)

theorem liftImage_perfect [Finite B] (hb : Nat.card B ≤ 2^m) :
    Group.IsPerfect (liftImage π m i) := by
  have := terminal_perfect π m i hb
  exact Group.IsPerfect.map _

def imageRead := (coord (residualRead π m) i).comp (liftImage π m i).subtype

include hp in
theorem image_onto [∀ j, Group.IsPerfect (T j)] : Surjective (imageRead π m i) := by
  intro x
  obtain ⟨g,hg⟩ := terminal_onto π hp m i x
  exact ⟨⟨reduceAxes π m g.val,mem_map_of_mem _ g.property⟩,hg⟩

theorem image_single [DecidableEq I] (x : liftImage π m i) :
    residualRead π m x.val = Pi.mulSingle i (imageRead π m i x) := by
  obtain ⟨x,g,hg,rfl⟩ := x
  exact terminal_single π m i ⟨g,hg⟩

theorem image_silent (x : liftImage π m i) :
    ∀ z ∈ (residualRead π m).ker, Commute x.val z := by
  obtain ⟨x,g,hg,rfl⟩ := x
  rw [← passiveRadical_image]
  rintro _ ⟨r,rfl⟩
  change reduceAxes π m g * reduceAxes π m r.val = reduceAxes π m r.val * reduceAxes π m g
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  apply MonoidHom.mem_ker.mp
  rw [reduceAxes,QuotientGroup.ker_mk']
  exact (le_iSup (axisDefect π m) i) (commutator_mem_commutator hg r.property)

theorem image_central : (imageRead π m i).ker ≤ center (liftImage π m i) := by
  classical
  intro x hx
  have hz : x.val ∈ (residualRead π m).ker := by
    rw [MonoidHom.mem_ker,image_single,MonoidHom.mem_ker.mp hx,Pi.mulSingle_one]
  exact mem_center_iff.mpr fun y => Subtype.ext (image_silent π m i y _ hz)

end Passive

end Mixed
end GI.LogSquared.Positions
end

