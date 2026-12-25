module

public import Isomorphism.LogSquared.QuotientRAM.Series

@[expose] public section

/-! # Every displayed level is the complete lift of a quotient chief factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

def level (j : ℕ) : Subgroup c.denote :=
  ((stage c j).group : Subgroup c.group).map c.project

instance normalLevel (j : ℕ) : (level c j).Normal :=
  (stage c j).normal.map c.project c.project_surjective

theorem full (j : ℕ) : (level c j).comap c.project = (stage c j).group :=
  Subgroup.comap_map_eq_self (c.ker_project.le.trans (bottom_le c j))

theorem first : level c 0 = ⊥ :=
  (Subgroup.map_eq_bot_iff (f := c.project) c.denominator).mpr c.ker_project.ge

theorem top : level c (length c) = ⊤ := by
  rw [level,last]
  exact Subgroup.map_top_of_surjective _ c.project_surjective

theorem quotient_step {j : ℕ} (h : j < length c) :
    ChiefStep (level c j) (level c (j+1)) := by
  have step := link c h
  constructor
  · refine lt_of_le_not_ge (Subgroup.map_mono step.strict.le) ?_
    intro le
    have u := Subgroup.comap_mono (f := c.project) le
    rw [full,full] at u
    exact step.strict.not_ge u
  intro N hn hlo hhi
  have a := Subgroup.comap_mono (f := c.project) hlo
  have b := Subgroup.comap_mono (f := c.project) hhi
  rw [full] at a b
  have lift := step.gap (N.comap c.project) (hn.comap _) a b
  rcases lift with eq | eq
  · exact Or.inl ((Subgroup.map_comap_eq_self_of_surjective c.project_surjective N).symm.trans
      (congrArg (Subgroup.map c.project) eq))
  exact Or.inr ((Subgroup.map_comap_eq_self_of_surjective c.project_surjective N).symm.trans
    (congrArg (Subgroup.map c.project) eq))

def prefixSeries (j : ℕ) (hj : j ≤ length c) : ChiefSeries c.denote (level c j) :=
  match j with
  | 0 => (first c).symm ▸ (ChiefSeries.bot : ChiefSeries c.denote ⊥)
  | i+1 => .step (prefixSeries i (Nat.le_of_succ_le hj)) (quotient_step c hj)

def series : ChiefSeries c.denote ⊤ :=
  top c ▸ prefixSeries c (length c) le_rfl

theorem generated (j : ℕ) :
    listGroup ((stage c j).gens.map c.project) = level c j := by
  exact (listGroup_map c.project (stage c j).gens).trans
    (congrArg (Subgroup.map c.project) (stage c j).generated)

end GI.LogSquared.QuotientChief
end
