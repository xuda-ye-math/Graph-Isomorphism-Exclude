module

public import GIReduce.LogSquared.Positions.TreeDualLocal

@[expose] public section

/-!
# Lift coordinate factors through a perfect central extension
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

variable {I G : Type} [Group G] [Finite G] [Group.IsPerfect G]
    {T : I → Type} [∀ i, Group (T i)] [Finite I] [DecidableEq I]
    {p : G →* ∀ i, T i}

omit [Group.IsPerfect G] [Finite I] in
theorem axes_exist (hp : Function.Surjective p) (i : I) :
    Nonempty (Lift p (MonoidHom.mulSingle T i)) := by
  apply exists_lift p hp
  exact Function.LeftInverse.injective (g := fun z => z i) fun x => Pi.mulSingle_eq_same _ _

omit [Finite G] in
theorem axes_generate (hz : p.ker ≤ center G)
    (D : ∀ i, Lift p (MonoidHom.mulSingle T i)) : (⨆ i, (D i).L) = ⊤ := by
  let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  have : Group.IsPerfect (⊤ : Subgroup G) := perfect_image e.toMonoidHom e.surjective
  apply top_unique
  apply CentralProjection.perfect_le p hz
  intro x _
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  obtain ⟨y,hy⟩ := (D i).onto (x i)
  exact ⟨y.val,(le_iSup (fun j => (D j).L) i) y.property,by rw [(D i).agrees y,hy]; rfl⟩

omit [Finite I] in
theorem axes_commute (i j : I) (hne : i ≠ j) (x : T i) (y : T j) :
    MonoidHom.mulSingle T i x * MonoidHom.mulSingle T j y =
      MonoidHom.mulSingle T j y * MonoidHom.mulSingle T i x := by
  change (Pi.mulSingle i x : ∀ k, T k) * Pi.mulSingle j y =
    Pi.mulSingle j y * Pi.mulSingle i x
  funext k
  by_cases hk : k = i
  · subst k
    simp [Pi.mulSingle_eq_of_ne hne]
  simp [Pi.mulSingle_eq_of_ne hk]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

