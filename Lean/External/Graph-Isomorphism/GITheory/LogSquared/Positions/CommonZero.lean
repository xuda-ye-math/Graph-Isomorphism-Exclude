module

public import GITheory.LogSquared.Positions.Components

@[expose] public section

/-!
# A nonzero vector annihilated by one nonzero operator in every component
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

theorem live {i : I} {u : Module.End E V} (hu : u ∈ D.ringAt i) (hne : u ≠ 0)
    {v : V} (hv : v ≠ 0) : ∃ a ∈ D.part i, u (a.val v) ≠ 0 := by
  let W : Submodule E V := {
    carrier := {x | ∀ a ∈ D.part i, u (a.val x) = 0}
    zero_mem' := fun a _ => by rw [map_zero,map_zero]
    add_mem' := fun hx hy a ha => by rw [map_add,map_add,hx a ha,hy a ha,add_zero]
    smul_mem' := fun c x hx a ha => by rw [map_smul,map_smul,hx a ha,smul_zero] }
  have hs (j : I) : StableFor (D.part j) W := by
    intro b hb x hx a ha
    by_cases hij : j = i
    · subst j
      exact hx _ ((D.part i).mul_mem ha hb)
    have hc := Subgroup.mem_centralizer_iff.mp (D.commute j i hij hb) a ha
    change u ((a*b).val x) = 0
    rw [hc]
    change (u * op J b) (a.val x) = 0
    rw [← D.commute_op hij b hb hu]
    exact (congrArg b.val (hx a ha)).trans (map_zero _)
  by_contra! h
  rcases D.simple W hs with e|e
  · exact hv (e.le (show v ∈ W from h))
  · exact hne (LinearMap.ext fun x =>
      (show x ∈ W from e.symm.le Submodule.mem_top) 1 ((D.part i).one_mem))

def vanishes (i : I) (v : V) : Prop :=
  ∃ u ∈ D.ringAt i, u ≠ 0 ∧ u v = 0

theorem common [Finite V] [Nontrivial V] (s : Finset I) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, D.vanishes i v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨v,hv,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,h⟩ := ih
    obtain ⟨u,hu,hne,w,hw,hw',he⟩ := D.zero_pair i
    obtain ⟨a,ha,ha'⟩ := D.live hw hw' hv
    refine ⟨_,ha',?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨u,hu,hne,DFunLike.congr_fun he (a.val v)⟩
    obtain ⟨z,hz,hz',he'⟩ := h j hj
    have hij : i ≠ j := by rintro rfl; contradiction
    refine ⟨z,hz,hz',?_⟩
    change (z * w) (a.val v) = 0
    rw [← D.commute_ring hij hw hz]
    change w ((z * op J a) v) = 0
    rw [← D.commute_op hij a ha hz]
    change w (a.val (z v)) = 0
    rw [he',map_zero,map_zero]

end Pieces
end Test

end GI.LogSquared.Positions
end

