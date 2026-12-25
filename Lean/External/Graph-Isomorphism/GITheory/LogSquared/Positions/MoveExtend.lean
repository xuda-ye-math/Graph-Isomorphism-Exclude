module

public import GITheory.LogSquared.Positions.MoveSpan

@[expose] public section

/-!
# Irreducibility descends and scalar extension cannot increase movement
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Descent
open GI.FiniteAlgebra Module
variable {K E G V : Type} [Group G] [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module E V] (ρ : LinearRight E G V)

variable {ι : Type} (b : Basis ι E V) (L : IntermediateField K E)
    (U : Submodule L (form b L))

variable (h : Defined ρ b L)
include h

theorem stable (hu : (localAction ρ b L h).Stable U) : ρ.Stable (up b L U) := by
  intro g
  rw [LinearRight.subspaces_act,up,Submodule.map_span]
  congr 1
  have he : (localAction ρ b L h).act g '' (U : Set (form b L)) = U :=
    congrArg SetLike.coe (hu g)
  rw [Set.image_image]
  have hx := congrArg (Set.image (form b L).subtype) he
  rw [Set.image_image] at hx
  exact hx

variable [Fintype ι] [FiniteDimensional E V]

theorem irreducible (hi : Test.Irreducible ρ) : Test.Irreducible (localAction ρ b L h) := by
  have : FiniteDimensional L (form b L) := Module.Finite.of_basis (b.restrictScalars L)
  intro W hw
  have hd := up_dim b L W
  rcases hi _ (stable ρ b L W h hw) with e | e
  · left
    rw [e,finrank_bot] at hd
    exact Submodule.finrank_eq_zero.mp hd.symm
  right
  rw [e,finrank_top,← dimension b L] at hd
  exact by_contradiction fun hn => (Submodule.finrank_lt hn).ne hd.symm

theorem amount_le (Y : Subgroup G) :
    amount ρ Y ≤ amount (localAction ρ b L h) Y := by
  have : FiniteDimensional L (form b L) := Module.Finite.of_basis (b.restrictScalars L)
  let τ := localAction ρ b L h
  have hf : up b L (fixed τ Y) ≤ fixed ρ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩ g hg
    exact congrArg Subtype.val (hx g hg)
  have hd : differences ρ Y ≤ up b L (differences τ Y) := by
    apply (differences_le _ _ _).mpr
    intro g hg
    let W := (up b L (differences τ Y)).comap (ρ.act g - LinearMap.id)
    have hw : W = ⊤ := full b L fun x => inside b L _ _ (difference τ Y hg x)
    intro x
    change x ∈ W
    rw [hw]
    exact Submodule.mem_top
  rw [amount_eq,amount_eq,dimension b L]
  have hc := Submodule.finrank_mono hf
  have he := Submodule.finrank_mono hd
  rw [up_dim] at hc he
  exact Nat.add_le_add he (Nat.sub_le_sub_left hc _)

end Descent
end Movement

end GI.LogSquared.Positions
end

