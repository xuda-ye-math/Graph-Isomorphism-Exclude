module

public import GITheory.LogSquared.Positions.Pattern

@[expose] public section

/-!
# From two subsets of component indices to a three-vector test
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
open GI.Linear
variable {E V I : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)}

namespace Pieces
variable (D : Pieces J I)

theorem shift (g : J) (i : I) {u : Module.End E V} (hu : u ∈ D.ringAt i) :
    g.val.conj u ∈ D.ringAt (D.perm g i) := by
  let φ := (LinearEquiv.conjAlgEquiv E g.val).toAlgHom
  have hle : D.ringAt i ≤ (D.ringAt (D.perm g i)).comap φ := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,ha,rfl⟩
    exact Scalar.mem _ (D.move g i a ha)
  exact hle hu

theorem push (g : J) (i : I) {v w : V} (hv : g.val v = v) (hw : g.val w = w)
    (h : D.changes i v w) : D.changes (D.perm g i) v w := by
  obtain ⟨u,hu,hz,hne⟩ := h
  refine ⟨_,D.shift g i hu,?_,?_⟩
  · rw [LinearEquiv.conj_apply_apply,g.val.symm_apply_eq.mpr hv.symm,hz,map_zero]
  rw [LinearEquiv.conj_apply_apply,g.val.symm_apply_eq.mpr hw.symm]
  exact (map_ne_zero_iff _ g.val.injective).mpr hne

theorem preserves (g : J) {v w : V} (hv : g.val v = v) (hw : g.val w = w)
    {a : Set I} (ha : ∀ i, D.changes i v w ↔ i ∈ a) :
    g ∈ Colors.setwise (RightAction.ofPerm D.perm) a := by
  intro i
  rw [← ha,← ha,RightAction.ofPerm_act,← map_inv]
  constructor
  · intro h
    have e := D.push g _ hv hw h
    rwa [map_inv,show (D.perm g) ((D.perm g)⁻¹ i) = i from (D.perm g).apply_symm_apply i] at e
  exact D.push g⁻¹ i (g.val.symm_apply_eq.mpr hv.symm) (g.val.symm_apply_eq.mpr hw.symm)

theorem three [Finite V] [Nontrivial V] [Finite I]
    {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] (p : J →* T)
    (hp : Function.Surjective p) (hk : D.perm.ker ≤ p.ker) {n : ℕ} (hn : 3 ≤ n) :
    Sees p n := by
  have h : (RightAction.ofPerm D.perm).toPerm.ker ≤ p.ker := by rwa [RightAction.toPerm_ofPerm]
  obtain ⟨a,b,t,ht⟩ := Colors.two_subsets _ p hp h
  obtain ⟨v,x,y,hx,hy⟩ := D.pair_sets a b
  refine ⟨[v,x,y],hn,t,fun g hg => ht g ?_⟩
  have hv := hg v (by simp)
  exact ⟨D.preserves g hv (hg x (by simp)) hx,D.preserves g hv (hg y (by simp)) hy⟩

end Pieces
end Test

end GI.LogSquared.Positions
end

