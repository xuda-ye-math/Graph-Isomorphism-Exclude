module

public import Isomorphism.LogSquared.MinimalRAM.Check

@[expose] public section

/-! # Every nonabelian minimal normal subgroup occurs at a unique position -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open GI.LogSquared.QuotientChief QuotientChief.Dispatch

variable {m : ℕ} (c : Cover (Fin m))

theorem slot (M : Subgroup c.group) [mn : M.Normal] (hd : c.denominator ≤ M)
    (hm : Nonabelian c (M.map c.project)) : ∃ i : Index c, Position c i M := by
  obtain ⟨⟨hn,hmin⟩,_⟩ := hm
  have l : ∃ k : ℕ, M ≤ level c k := ⟨length c,le_top.trans (last c).ge⟩
  have nz : Nat.find l ≠ 0 := by
    intro h
    have h0 := Nat.find_spec l
    rw [h] at h0
    exact hmin.nontrivial ((Subgroup.map_eq_bot_iff M).mpr
      ((show M ≤ c.denominator from h0).trans c.ker_project.ge))
  let i : Index c := ⟨Nat.find l - 1,by
    have h : Nat.find l ≤ length c := Nat.find_min' l (le_top.trans (last c).ge)
    omega⟩
  have ml : ¬ M ≤ level c i := Nat.find_min l (by dsimp [i]; omega)
  have mu : M ≤ level c (i.val+1) := by
    rw [show i.val+1 = Nat.find l by dsimp [i]; omega]
    exact Nat.find_spec l
  have step := between c i
  refine ⟨i,hd,?_,?_⟩
  · exact (step.gap _ inferInstance le_sup_right (sup_le mu step.strict.le)).resolve_left
      fun eq => ml (le_sup_left.trans eq.le)
  have ns := (normal c i).map c.project c.project_surjective
  have inf : M.map c.project ⊓ (level c i).map c.project = ⊥ :=
    (hmin.inf_eq_bot_or_le (N := (level c i).map c.project)).resolve_right (by
      intro h
      apply ml
      have e : c.project.ker ≤ level c i := c.ker_project.le.trans (bottom_le c i)
      exact ((Subgroup.map_le_iff_le_comap).mp h).trans (Subgroup.comap_map_eq_self e).le)
  have z : (M ⊓ level c i).map c.project = ⊥ :=
    bot_unique ((le_inf (Subgroup.map_mono inf_le_left)
      (Subgroup.map_mono inf_le_right)).trans inf.le)
  exact ((Subgroup.map_eq_bot_iff _).mp z).trans c.ker_project.le

theorem exclusive {i j : Index c} {M : Subgroup c.group}
    (p : Position c i M) (q : Position c j M) : i = j := by
  have one : ∀ t u : Index c, Position c t M → Position c u M → ¬ t < u := by
    intro t u a b lt
    have le : M ≤ level c u := (le_sup_left.trans a.spans.le).trans (ladder c lt)
    have d : M ≤ c.denominator := (le_inf le_rfl le).trans b.separate
    exact (between c t).strict.not_ge
      (a.spans.ge.trans (sup_le (d.trans (bottom_le c t)) le_rfl))
  exact le_antisymm (not_lt.mp (one _ _ q p)) (not_lt.mp (one _ _ p q))

end GI.LogSquared.MinimalRAM
end
