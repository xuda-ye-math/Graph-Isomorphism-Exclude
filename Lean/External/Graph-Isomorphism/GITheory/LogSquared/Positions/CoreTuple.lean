module

public import GITheory.LogSquared.Positions.CoreMotion
public import GITheory.LogSquared.Positions.TrialCount
public import GITheory.Group.Linear.Residual

@[expose] public section

/-!
# The fourteen-vector test for a noncentral normal class-two core
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open GI.Linear Subgroup
open scoped GI.Linear
variable [Finite V] {p : J →* T}

theorem scalar_basis (hj : Linear.Irreducible J.subtype)
    (hm : finrank (scalars J) V ≤ n) :
    ∃ l : List V, l.length ≤ n ∧ ∀ g : J, (∀ v ∈ l, g.val v = v) → g = 1 := by
  let _ : Field (scalars J) := (schur hj).toField
  let _ : Module.Finite (scalars J) V := Module.Finite.of_finite
  let b := Module.finBasis (scalars J) V
  refine ⟨(List.finRange _).map b,by simpa using hm,?_⟩
  intro g hg
  have e : whole g = LinearMap.id := b.ext fun i => hg _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  exact Subtype.ext (LinearEquiv.ext fun v => DFunLike.congr_fun e v)

variable [IsSimpleGroup T] [Group.IsPerfect T] [Finite E]
    (c : Critical p) {A F : Subgroup J} [A.Normal] [F.Normal]
    (h : Linear.Core A F)
include c h

theorem Critical.base_core (hf : ¬ F ≤ center J) :
    ∃ l : List V, l.length ≤ 14 ∧ ∀ g : J, (∀ v ∈ l, g.val v = v) → g = 1 := by
  rcases le_or_gt (finrank (scalars J) V) 14 with hm|hm
  · exact scalar_basis c.primitive.1 hm
  obtain ⟨x,hx⟩ := regular_tuple (fun _ => c.fixed_power h hf) (c.order_trials h hf hm)
  exact ⟨(List.finRange _).map x,by simp,fun g hg =>
    hx g fun i => hg _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)⟩

theorem Critical.class_two (hf : ¬ F ≤ center J) : Sees p 14 := by
  obtain ⟨l,hl,he⟩ := c.base_core h hf
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  exact ⟨l,hl,t,fun g hg => by rw [he g hg,map_one]; exact Ne.symm ht⟩

end Test

end GI.LogSquared.Positions
end

