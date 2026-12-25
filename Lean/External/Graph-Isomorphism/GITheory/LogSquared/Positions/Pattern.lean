module

public import GITheory.LogSquared.Positions.CommonZero

@[expose] public section

/-!
# Three vectors realize two arbitrary subsets of commuting factors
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

def changes (i : I) (v w : V) : Prop :=
  ∃ u ∈ D.ringAt i, u v = 0 ∧ u w ≠ 0

theorem other {i j : I} (hij : i ≠ j) {a : J} (ha : a ∈ D.part i) (v w : V) :
    D.changes j v (a.val w) ↔ D.changes j v w := by
  have e (u : Module.End E V) (hu : u ∈ D.ringAt j) :
      u (a.val w) = 0 ↔ u w = 0 := by
    change (u * op J a) w = 0 ↔ _
    rw [← D.commute_op hij a ha hu]
    exact map_eq_zero_iff a.val a.val.injective
  exact ⟨fun ⟨u,hu,hv,hw⟩ => ⟨u,hu,hv,mt (e u hu).mpr hw⟩,
    fun ⟨u,hu,hv,hw⟩ => ⟨u,hu,hv,mt (e u hu).mp hw⟩⟩

theorem realize {v : V} (hv : v ≠ 0) (h : ∀ i, D.vanishes i v) (s : Finset I) :
    ∃ w : V, w ≠ 0 ∧ ∀ i, D.changes i v w ↔ i ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨v,hv,fun i => ?_⟩
    simp [changes]
  | @insert i s _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨u,hu,hne,hz⟩ := h i
    obtain ⟨a,ha,hm⟩ := D.live hu hne hw
    refine ⟨a.val w,(map_ne_zero_iff _ a.val.injective).mpr hw,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact iff_of_true ⟨u,hu,hz,hm⟩ (Finset.mem_insert_self _ _)
    rw [D.other (Ne.symm hj) ha,he,Finset.mem_insert,or_iff_right hj]

theorem pair_sets [Finite I] [Finite V] [Nontrivial V] (a b : Set I) :
    ∃ v x y : V, (∀ i, D.changes i v x ↔ i ∈ a) ∧ (∀ i, D.changes i v y ↔ i ∈ b) := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨v,hv,h⟩ := D.common Finset.univ
  have ha := D.realize hv (fun i => h i (Finset.mem_univ _))
  obtain ⟨x,_,hx⟩ := ha a.toFinset
  obtain ⟨y,_,hy⟩ := ha b.toFinset
  exact ⟨v,x,y,by simpa using hx,by simpa using hy⟩

end Pieces
end Test

end GI.LogSquared.Positions
end

