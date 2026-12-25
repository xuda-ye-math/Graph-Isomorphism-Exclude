module

public import GIReduce.LogSquared.Positions.TreeDualSocleLast
public import GITheory.Bound.Solvable.Action

@[expose] public section

/-!
# Trivial joint defect forces a solvable action on the radical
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
open Function GI.Faithful.Layer
variable {B I : Type} [Group B] [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Group.IsPerfect (T i)] (π : B →* ∀ i, T i) (hp : Surjective π) (m : ℕ)

include hp in
theorem axes_cover (L : Subgroup B) (h : ∀ i, terminalAxis π m i ≤ L) :
    Surjective (π.comp L.subtype) := by
  classical
  intro y
  change y ∈ (π.comp L.subtype).range
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  obtain ⟨x,hx⟩ := terminal_onto π hp m i (y i)
  exact ⟨⟨x.val,h i x.property⟩,(terminal_single π m i x).trans (by rw [hx])⟩

include hp in
theorem kernel_action [Group.IsSolvable π.ker] (h : jointDefect π m = ⊥) :
    SolvableAction π.ker := by
  let f := conjugation π.ker
  have hh : ∀ i, terminalAxis π m i ≤ f.ker := by
    intro i
    rw [show f.ker = _ from conjugation_kernel π.ker,
      ← commutator_eq_bot_iff_le_centralizer]
    exact bot_unique ((le_iSup (axisDefect π m) i).trans h.le)
  apply Group.isSolvable_of_surjective (f := f.rangeRestrict.comp π.ker.subtype)
  rintro ⟨_,x,rfl⟩
  obtain ⟨y,hy⟩ := axes_cover π hp m _ hh (π x)
  change π y.val = π x at hy
  refine ⟨⟨x / y.val,MonoidHom.mem_ker.mpr (by rw [map_div,hy,div_self'])⟩,?_⟩
  apply Subtype.ext
  change f (x / y.val) = f x
  rw [map_div,MonoidHom.mem_ker.mp y.property,div_one]

include hp in
theorem derived_commutes [Group.IsSolvable π.ker] [Finite B] (hb : Nat.card B ≤ 2^m)
    (h : jointDefect π m = ⊥) :
    Subgroup.derivedSeries B m ≤ centralizer (π.ker : Set B) :=
  commutator_eq_bot_iff_le_centralizer.mp
    ((action_criterion π.ker hb).mp (kernel_action π hp m h))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

