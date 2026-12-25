module

public import GIReduce.LogSquared.Positions.TreeDualAxis
public import GITheory.Group.Semisimple.CentralProjection

@[expose] public section

/-!
# The simple quotient survives on every detecting representation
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

variable {G Q T J : Type} [Group G] [Group Q] [Group T] [IsSimpleGroup T] [Group J]
    {p : G →* Q} {f : T →* Q} (D : Lift p f)

theorem descend [Nontrivial J] (a : D.L →* J) (ho : Surjective a)
    (hz : p.ker ≤ center G) :
    ∃ q : J →* T, Surjective q ∧ q.ker ≤ center J ∧ ∀ x, q (a x) = D.proj x := by
  have hn : a.ker ≠ ⊤ := by
    intro he
    obtain ⟨y,hy⟩ := exists_ne (1 : J)
    obtain ⟨x,rfl⟩ := ho y
    exact hy (MonoidHom.mem_ker.mp (by rw [he]; exact mem_top x))
  have hk : a.ker ≤ D.proj.ker := (a.ker.map_eq_bot_iff).mp
    ((a.normal_ker.map D.proj D.onto).eq_bot_or_eq_top.resolve_right (fun h => hn (D.minimal _ h)))
  let s : {b : D.L →* T // a.ker ≤ b.ker} := ⟨D.proj,hk⟩
  let q := a.liftOfSurjective ho s
  have he (x : D.L) : q (a x) = D.proj x :=
    a.liftOfRightInverse_comp_apply _ (rightInverse_surjInv ho) s x
  refine ⟨q,fun y => ?_,?_,he⟩
  · obtain ⟨x,rfl⟩ := D.onto y
    exact ⟨a x,he x⟩
  intro y hy
  obtain ⟨x,rfl⟩ := ho y
  have hc : x.val ∈ center G := hz (MonoidHom.mem_ker.mpr (by
    rw [D.agrees,← he,MonoidHom.mem_ker.mp hy,map_one]))
  apply mem_center_iff.mpr
  intro z
  obtain ⟨w,rfl⟩ := ho z
  rw [← map_mul,← map_mul]
  exact congrArg a (Subtype.ext (mem_center_iff.mp hc w.val))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

