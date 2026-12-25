module

public import GITheory.LogSquared.Positions.MoveProfile
public import GITheory.LogSquared.Positions.ImageTest

@[expose] public section

/-!
# The linear action of the whole flag group on a simple interval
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

abbrev Space (U W : Submodule E V) := W ⧸ U.submoduleOf W

def onUpper : LinearRight E Y W where
  act g := (ρ.act g.val).restrict (fun x hx => h.large _ g.property x hx)
  act_one _ := Subtype.ext (ρ.act_one _)
  act_mul _ _ _ := Subtype.ext (ρ.act_mul _ _ _)

include h

theorem lower_stable : (onUpper ρ Y h).Stable (U.submoduleOf W) := by
  intro g
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact h.small _ g.property _ hv
  intro v hv
  exact ⟨_,show (onUpper ρ Y h).act g⁻¹ v ∈ U.submoduleOf W from
    h.small _ (Y.inv_mem g.property) _ hv,(onUpper ρ Y h).vectors.inv_act v g⟩

def onStep : LinearRight E Y (Space U W) :=
  (onUpper ρ Y h).quotient (U.submoduleOf W) (lower_stable ρ Y h)

theorem step_dim [FiniteDimensional E V] :
    finrank E (Space U W) = finrank E W - finrank E U := by
  have he := (U.submoduleOf W).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe h.strict.le).finrank_eq] at he
  exact Nat.eq_sub_of_add_eq he

theorem step_ker {H : Subgroup G} (hle : H ≤ Y) :
    Silent ρ H U W ↔ H.subgroupOf Y ≤ (Test.matrix (onStep ρ Y h)).ker := by
  rw [Test.matrix_ker]
  constructor
  · intro hs g hg
    apply (Test.ker_iff _ g).mpr
    intro x
    obtain ⟨v,rfl⟩ := (U.submoduleOf W).mkQ_surjective x
    exact ((onUpper ρ Y h).fixed_iff _ (lower_stable ρ Y h) v g).mpr (hs _ hg v v.property)
  intro hs g hg x hx
  let y : Y := ⟨g,hle hg⟩
  exact Test.trivial_on_quotient (onUpper ρ Y h) _ (lower_stable ρ Y h)
    (g := y) (hs hg) ⟨x,hx⟩

end Movement

end GI.LogSquared.Positions
end

