module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Outer
public import GIReduce.Bound.Ordinary.Elementary.SlotWeight
public import GIReduce.Bound.Ordinary.Elementary.SlotBound
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Trace

@[expose] public section

/-!
# Logarithmic charge for the selected slots of a packing

Every perfect step of the actual centralizer trace enters the
independent family. No unselected nonabelian steps are charged
separately. The additive logarithmic forms include rounded widths.
-/

namespace GI.Vector.Affine.Frame.Selection

open GI.Vector.Source GI.Simple GI.Selection

variable {p d a R c : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] {K : N.NormalNode}
    {B : N.Packing K a R} (z : Selection B)
    {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)

include S hπ

theorem cost (hc : 1 ≤ c) (ho : OuterSections c) :
    ∏ i, minIndex (z.family.T i) ≤ Nat.card X ^ (2*c) := by
  obtain ⟨W⟩ := z.independent
  exact S.slot_bound π hπ W hc ho

theorem cost_classified (main : GI.CFSG.Factors) :
    ∏ i, minIndex (z.family.T i) ≤ Nat.card X ^ (2*GI.CFSG.Scale.outerPower) :=
  z.cost S π hπ GI.CFSG.Scale.outerPower_pos (.of_order main.outer_order)

theorem cost_solvable (ho : OuterSolvable.{0}) :
    ∏ i, minIndex (z.family.T i) ≤ Nat.card X ^ 2 :=
  z.cost S π hπ (le_refl 1) (.of_solvable ho)

variable {w : z.family.I → ℕ} (hw : ∀ i, w i ≤ Source.width (z.family.T i))

include hw

theorem weighted (hc : 1 ≤ c) (ho : OuterSections c) :
    2 ^ omegaSum w ≤ Nat.card X ^ (2*c*5) :=
  weight_power z.family.T hw (z.cost S π hπ hc ho)

theorem weighted_log (hc : 1 ≤ c) (ho : OuterSections c) :
    omegaSum w ≤ 2*c*10 * Nat.log 2 (Nat.card X) :=
  weight_log z.family.T hw (z.cost S π hπ hc ho)

end GI.Vector.Affine.Frame.Selection
