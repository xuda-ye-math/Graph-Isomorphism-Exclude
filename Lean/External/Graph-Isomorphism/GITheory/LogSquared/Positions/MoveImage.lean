module

public import GITheory.LogSquared.Positions.MoveSection

@[expose] public section

/-!
# Irreducibility and the profile on the faithful section image
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable (h : Step ρ Y U W)

include h

theorem simple_step : Test.Irreducible (onStep ρ Y h) := by
  intro D hd
  let q := (U.submoduleOf W).mkQ
  let P := (D.comap q).map W.subtype
  have hm (v : W) : v.val ∈ P ↔ q v ∈ D := by
    constructor
    · rintro ⟨u,hu,he⟩
      exact (show u = v from Subtype.ext he) ▸ (show q u ∈ D from hu)
    exact fun hx => ⟨v,hx,rfl⟩
  have hp : StableOn ρ Y P := by
    rintro g hg _ ⟨v,hv,rfl⟩
    let a : Y := ⟨g,hg⟩
    apply (hm ((onUpper ρ Y h).act a v)).mpr
    exact (show D.map ((onStep ρ Y h).act a) ≤ D from (hd a).le)
      ⟨q v,hv,rfl⟩
  have hu : U ≤ P := by
    intro v hv
    apply (hm ⟨v,h.strict.le hv⟩).mpr
    rw [show q ⟨v,h.strict.le hv⟩ = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hv]
    exact D.zero_mem
  rcases h.adjacent P hp hu (by rintro _ ⟨v,_,rfl⟩; exact v.property) with h₁|h₁
  · left
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨v,rfl⟩ := (U.submoduleOf W).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h₁.le ((hm v).mpr hx))
  · right
    apply top_unique
    intro x _
    obtain ⟨v,rfl⟩ := (U.submoduleOf W).mkQ_surjective x
    exact (hm v).mp (h₁.ge v.property)

theorem image_profile [Finite E] [Finite V] (main : CFSG) :
    ProfileBound (Test.matrix (onStep ρ Y h)).range
      (finrank E W - finrank E U) RankLayer.exponent (RankLayer.scale * Nat.clog 2 (Nat.card E)) := by
  let _ : FiniteDimensional E V := Module.Finite.of_finite
  have hd := step_dim ρ Y h
  have : Nontrivial (Space U W) := (finrank_pos_iff (R := E)).mp
    (hd.symm ▸ Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt h.strict))
  rw [← hd]
  have : Finite (Space U W) := Module.finite_of_finite E
  intro I _ T _ _ _ _ p hp
  exact RankLayer.joint main (Test.image_irreducible _ (simple_step ρ Y h)) p hp

end Movement

end GI.LogSquared.Positions
end

