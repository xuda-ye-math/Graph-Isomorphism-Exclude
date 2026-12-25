module

public import GIReduce.LogSquared.Positions.TreeDualImageProbe

@[expose] public section

/-!
# The joint kernel of the original active and passive readings is solvable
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
open Function
variable {H P Z I O : Type} [Group H] [Group P] {p r : ℕ}
    {B : O → PassiveFactor p r} (data : PassiveData P Z B)
    (q : H →* P) {X : I → Type} [∀ i, Group (X i)] [∀ i, Finite (X i)]
    (x : ∀ i, H →* X i) (active : List I) (passive : List O)
    (ha : ∀ i, i ∈ active) (hb : ∀ i, i ∈ passive)
    (hj : ∀ g, q g = 1 → (∀ i, x i g = 1) → g = 1)

def oldProbes : List (Cut.Probe H) :=
  active.map (fun i => localProbe (x i)) ++
  passive.map (fun i => localProbe ((data.factor i).comp q))

include ha hb hj in
theorem old_solvable : Group.IsSolvable (Cut.joint (oldProbes data q x active passive)) := by
  have := data.solvable
  let J := Cut.joint (oldProbes data q x active passive)
  let u := data.base.rangeRestrict.comp (q.comp J.subtype)
  apply Group.isSolvable_of_isSolvable_injective (f := u)
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  have hk := (probe_joint x active _ g.val).mp g.property
  have hp := (probe_joint (fun i => (data.factor i).comp q) passive [] g.val).mp
    (by rw [List.append_nil]; exact hk.2)
  exact mem_bot.mpr (Subtype.ext (hj g.val (data.joint _
    (congrArg Subtype.val (MonoidHom.mem_ker.mp hg)) (fun i => hp.1 i (hb i)))
    (fun i => hk.1 i (ha i))))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

