module

public import GITheory.LogSquared.Positions.SectionKernel

@[expose] public section

/-!
# Lifting separating tuples without increasing their lengths
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V H T : Type} [Field E] [AddCommGroup V] [Module E V] [Group H]
    [Group T] (ρ : LinearRight E H V) (p : H →* T)

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module E W]

theorem lift (τ : LinearRight E H W) (f : W → V)
    (hf : ∀ g w, ρ.act g (f w) = f w → τ.act g w = w)
    (h : Detect τ p n) : Detect ρ p n := by
  obtain ⟨l,hl,t,ht⟩ := h
  refine ⟨l.map f,by simpa using hl,t,fun g hg => ht g ?_⟩
  exact fun w hw => hf g w (hg _ (List.mem_map.mpr ⟨w,hw,rfl⟩))

variable (U : Submodule E V) (hU : ρ.Stable U)

theorem lift_subspace (h : Detect (onSubspace ρ U hU) p n) : Detect ρ p n :=
  lift ρ p _ Subtype.val (fun _ _ e => Subtype.ext e) h

theorem lift_quotient (h : Detect (ρ.quotient U hU) p n) : Detect ρ p n := by
  obtain ⟨f,hf⟩ := U.mkQ_surjective.hasRightInverse
  apply lift ρ p _ f _ h
  intro g w he
  exact (congrArg ((ρ.quotient U hU).act g) (hf w).symm).trans
    ((congrArg U.mkQ he).trans (hf w))

end Test

end GI.LogSquared.Positions
end

