module

public import GITheory.Group.Height.Section.Restriction

@[expose] public section

/-!
# Height is monotone on sections

Each residual is preserved by every homomorphism. The successor
formula gives a direct induction, without choosing chief series or
simultaneous diagonal representatives.
-/

namespace GI.Height

open Function Subgroup Simple

variable (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include main

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] {j : ℕ}

section LocalEstimates

include estimates

theorem residual.preserved_of_estimates (f : H →* G) (j : ℕ) :
    residual j H ≤ (residual j G).comap f := by
  induction j using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [zero,zero,Subgroup.comap_top]
    | succ j =>
      have hi : ∀ k ≤ j, residual k H ≤ (residual k G).comap f :=
        fun k hk => ih k (Nat.lt_succ_of_le hk)
      intro x hx
      let y : residual j H := ⟨x,antitone H (Nat.le_succ j) hx⟩
      let r := restrict f (hi j le_rfl)
      obtain ⟨hd,hk⟩ := (mem_succ y).mp hx
      apply (mem_succ (r y)).mpr
      refine ⟨Subgroup.map_derivedSeries_le_derivedSeries r 1 ⟨y,hd,rfl⟩,?_⟩
      intro T _ _ _ _ p hp ht hc
      by_contra he
      obtain ⟨S,_,_,_,_,q,hq,ha,hn⟩ := separate_restriction main estimates f hi p hp
        (paid_iff.mpr ⟨ht,hc⟩) y he
      exact hn (hk S q hq (paid_iff.mp ha).1 (paid_iff.mp ha).2)

theorem At.injective_of_estimates (f : H →* G) (hf : Injective f) (h : At j G) : At j H := by
  have he := residual.preserved_of_estimates main estimates f j
  rw [residual.bot.mpr h] at he
  change residual j H ≤ f.ker at he
  rw [f.ker_eq_bot_iff.mpr hf] at he
  exact residual.bot.mp (bot_unique he)

theorem At.subgroup_of_estimates (h : At j G) (D : Subgroup G) : At j D :=
  At.injective_of_estimates main estimates D.subtype D.subtype_injective h

theorem At.section_of_estimates (h : At j G) (hs : IsSection G H) : At j H := by
  obtain ⟨D,f,hf⟩ := hs
  exact (At.subgroup_of_estimates main estimates h D).image f hf

theorem height.section_of_estimates (hs : IsSection G H) : height H ≤ height G :=
  height.le_iff.mpr (At.section_of_estimates main estimates (height.at_height G) hs)

theorem height.subgroup_of_estimates (D : Subgroup G) : height D ≤ height G :=
  height.le_iff.mpr (At.subgroup_of_estimates main estimates (height.at_height G) D)

theorem height.perm_section_of_estimates {X : Type} [Finite X] (hs : IsSection (Equiv.Perm X) H) :
    height H ≤ 2^564 * CFSG.Scale.cube * (Nat.log 2 (Nat.card X) + 1) := by
  obtain ⟨D,f,hf⟩ := hs
  exact (height.le_iff.mpr ((height.at_height D).image f hf)).trans
    (permutation_log main estimates D)

end LocalEstimates

section Solvable

variable (outer : OuterSolvable.{0})

include outer

theorem residual.preserved (f : H →* G) (j : ℕ) :
    residual j H ≤ (residual j G).comap f :=
  residual.preserved_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor f j

theorem At.injective (f : H →* G) (hf : Injective f) (h : At j G) : At j H :=
  At.injective_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor f hf h

theorem At.subgroup (h : At j G) (D : Subgroup G) : At j D :=
  At.subgroup_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor h D

theorem At.section (h : At j G) (hs : IsSection G H) : At j H :=
  At.section_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor h hs

theorem height.section (hs : IsSection G H) : height H ≤ height G :=
  height.section_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor hs

theorem height.subgroup (D : Subgroup G) : height D ≤ height G :=
  height.subgroup_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor D

theorem height.perm_section {X : Type} [Finite X] (hs : IsSection (Equiv.Perm X) H) :
    height H ≤ 2^564 * CFSG.Scale.cube * (Nat.log 2 (Nat.card X) + 1) :=
  height.perm_section_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor hs

end Solvable

end GI.Height

