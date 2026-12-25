module

public import GIReduce.LogSquared.Positions.TreeDualSite

@[expose] public section

/-!
# Construct the restriction on a semisimple action with large central product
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
variable {G L I : Type} [Group G] [Group L] {T : I → Type} [∀ i, Group (T i)]
    {b : ℕ}

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V)) (E : Subgroup G) [E.Normal] [Finite V]
    [IsSemisimpleModule (Family.algebra σ) V]

theorem site_exists (hi : Injective σ) (p : E →* ∀ i, T i) (hp : Surjective p)
    (hz : p.ker ≤ center E) (hs : Small b (G ⧸ E)) (hl : ∀ i, 2^b < Nat.card (T i)) :
    ∃ s : Site G (quiet σ E).range T b, s.E = E ∧ s.K = innerPreimage σ E ∧
      s.passive = (quiet σ E).rangeRestrict ∧
      ∀ x : E, ∃ y : s.K, y.val = x.val ∧ s.p (s.read y) = p x := by
  have := restrict_normal σ E
  have hn : Injective ((loud σ E).domRestrict E) := by
    rw [loud_restrict]
    exact active_faithful _ (hi.comp E.subtype_injective)
  obtain ⟨u,hu⟩ := read_exists E (loud σ E) hn
  have hk : E ≤ (quiet σ E).rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact quiet_kernel σ E
  have hread (x : innerPreimage σ E) (h : (quiet σ E).rangeRestrict x.val = 1) :
      (u x).val = x.val :=
    together E σ hi ((MonoidHom.mem_ker.mp (quiet_kernel σ E (u x).property)).trans
      (congrArg Subtype.val h).symm) (hu x)
  refine ⟨⟨E,innerPreimage σ E,inferInstance,inferInstance,le_inner σ E,
    (quiet σ E).rangeRestrict,hk,u,hread,p,hp,hz,hs,quiet_small σ E hs,hl⟩,rfl,rfl,rfl,?_⟩
  intro x
  let y := inclusion (le_inner σ E) x
  exact ⟨y,rfl,congrArg p (Subtype.ext (hread y (MonoidHom.mem_ker.mp (hk x.property))))⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

