module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSpanAction

@[expose] public section

/-!
# Construct a faithful representation of the simple quotient on a space of square dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Module GI.Linear
variable {T E V : Type} [Group T] [Field E] [AddCommGroup V] [Module E V]
    (J : Subgroup (V ≃ₗ[E] V))

def squareAction (T E : Type) [Group T] [Field E] (r : ℕ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module E X) (_ : FiniteDimensional E X)
    (u : T →* (X ≃ₗ[E] X)), Injective u ∧ finrank E X ≤ r^2

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem center_killed (f : J →* T) (hf : Surjective f) : center J ≤ f.ker := by
  intro x hx
  have he : f x ∈ center T := by
    apply mem_center_iff.mpr
    intro y
    obtain ⟨y,rfl⟩ := hf y
    rw [← map_mul,← map_mul,mem_center_iff.mp hx y]
  rwa [Simple.center_bot,mem_bot,← MonoidHom.mem_ker] at he

theorem square_from_span [FiniteDimensional E V] {r : ℕ} (hv : finrank E V ≤ r)
    (f : J →* T) (hf : Surjective f) (hc : f.ker ≤ center J) : squareAction T E r := by
  let s : {g : J →* (imageSpan J ≃ₗ[E] imageSpan J) // f.ker ≤ g.ker} :=
    ⟨spanAction J,by rw [span_kernel]; exact hc⟩
  let u := f.liftOfSurjective hf s
  have hu (x : J) : u (f x) = spanAction J x :=
    f.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hf) s x
  refine ⟨imageSpan J,inferInstance,inferInstance,inferInstance,u,?_,?_⟩
  · apply (MonoidHom.ker_eq_bot_iff u).mp
    apply bot_unique
    intro y hy
    obtain ⟨x,rfl⟩ := hf y
    rw [MonoidHom.mem_ker,hu,← MonoidHom.mem_ker,span_kernel] at hy
    exact mem_bot.mpr (center_killed J f hf hy)
  · apply (imageSpan J).finrank_le.trans
    rw [Module.finrank_linearMap,pow_two]
    exact Nat.mul_le_mul hv hv

end Passive

end Mixed
end GI.LogSquared.Positions
end

