module

public import GIReduce.LogSquared.Positions.TreePassiveGap
public import GIReduce.LogSquared.Positions.TreePassiveProjection

@[expose] public section

/-! # A strict gap from solvable intersections on small supports -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.LocalGap

open Subgroup
variable {G I Q : Type} [Group G] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named G I) (π : G →* Q) (f : ∀ i, G →* T i)

variable [Fintype I] (t : ℕ)

abbrev part (B : Finset I) := Passive.join A π.ker t ⊓ supported π f B

theorem sufficient (h : Labels A π f) (J : Subgroup G)
    (localSol : ∀ B : Finset I, B.card ≤ 4*t →
      Group.IsSolvable (part A π f t B ⊓ J : Subgroup G)) :
    Gap (A.onGroup J.subtype) (π.ker.subgroupOf J) t := by
  classical
  intro H hH hN hne
  by_contra! hm
  let P := H.map J.subtype
  have hp : Group.IsPerfect P := Group.IsPerfect.map _
  have hi : P ≤ π.ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact hN hv
  have m : A.movement P ≤ 4*t := (amount A J.subtype H).le.trans hm
  let B := A.support P
  have hb : B.card ≤ 4*t := (A.support_le P).trans m
  have he : P ≤ supported π f B := by
    intro g hg
    apply (supported_iff π f B g).mpr
    refine ⟨hi hg,fun i hn => ?_⟩
    exact inactive A π f h i (fun ha =>
      hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)) hg
  have hl : P ≤ part A π f t B ⊓ J :=
    le_inf (le_inf (contains A _ _ P hi ⟨hp,m⟩) he) (Subgroup.map_subtype_le _)
  have _ := localSol B hb
  have _ := Group.isSolvable_of_isSolvable_injective (inclusion_injective hl)
  have _ : Nontrivial P := P.nontrivial_iff_ne_bot.mpr
    (mt (map_eq_bot_iff_of_injective H J.subtype_injective).mp hne)
  exact Group.IsPerfect.not_isSolvable P inferInstance

end GI.LogSquared.Positions.Mixed.Passive.LocalGap
end
