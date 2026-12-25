module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSwitchCost

@[expose] public section

/-!
# Specialize to the absolute cutoff and carry the size of the recursive frames
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Service
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
    (v : Instance p Y z)
attribute [local instance] Instance.eqGroup jointDefect_normal

attribute [local instance] Instance.finite_source Instance.fields
variable {Q : Type} [Group Q] [Finite Q] [DecidableEq Q]
    (q : v.q.H →* Q) (hq : Surjective q) [Group.IsSolvable q.ker] (hr : RadicalFree Q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (main : CFSG) (c : CoverFacts)
    (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
    [Group.IsSolvable (perm v.q.incl).toPerm.range]
    [DecidableEq (Survivors P tables 512 z.r)] [Fintype (Survivors P tables 512 z.r)]
    (facts : PolarFacts)
variable {ℓ : ℕ} (S : PanelState p ℓ v.P) (U : Bases v)

local notation "pick₀" => (fun j : Survivors P tables 512 z.r => Subtype.val j)
local notation "pairs₀" => resolvedPairs v q hq hr P tables main c gap S.prime S.window.threshold S.fits 512 le_rfl facts
local notation "kernel₀" => resolvedPairs_bound v q hq hr P tables main c gap S.prime S.window.threshold S.fits 512 le_rfl facts

def completeChange : Change v S.radius ℓ := by
  have hs : Small ℓ v.q.H := v.smallGroup S.axes Small.of_solvable
  have bounds := paired_parameters v q hq P pick₀ Subtype.val_injective pairs₀ kernel₀
    main gap hs S.window
  exact {
    step := stateChange v q hq hr P tables main c gap S.prime S.window.threshold S.fits 512 le_rfl facts hs S U
    index := state_exponent v q hq hr P tables main c gap S.prime S.window.threshold S.fits 512 le_rfl facts hs S U
    area := fun _ => bounds.2
    scan := fun _ => bounds.1
    width := fun _ => width_total v q hq P pick₀ Subtype.val_injective pairs₀ kernel₀ main gap hs
    period := fun _ => period_total v q hq P pick₀ Subtype.val_injective pairs₀ kernel₀ main gap hs
    radius := fun _ => (radius_bounds S.window.positive).2
    scale := fun _ _ => rfl }

end Passive

end Mixed
end GI.LogSquared.Positions
end

