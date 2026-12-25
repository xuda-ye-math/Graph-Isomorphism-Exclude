module

public import GIReduce.Bound.LogSquared.VisibleTable.Branch

@[expose] public section

/-!
# Passing a stable table to the next chief factor
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Series GI.ChiefStep GI.Faithful.Ordinary.Table.Local
variable (ρ : RightAction H (Fin n)) (hi : μ.ker ≤ D.embed.range)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k)
    {B U : Subgroup H} [B.Normal] [U.Normal] (K : Factor s B U)
    (hj : (μ.comp D.embed).ker ≤ B)
    (hs : ¬ IsMulCommutative (sectionGroup B U) → Factor.ShortPower B U N)
    (next : Series.Solver F c w u U) (hb : B ≤ ρ.toPerm.ker) (M : Cells H n)

def Metered (J : Subgroup H) (meter : Meter) (s W A i b : ℕ)
    {U : Subgroup H} (next : Series.Solver F c w u U) : Prop :=
  ∀ {n} (ρ : RightAction H (Fin n)) (hb : U ≤ ρ.toPerm.ker) (M : Cells H n),
    1 ≤ n → n ≤ W^4 → Report f meter s (charge A n i b) (next ρ hb M)
      (Compatible ρ (entries M) ∧ Row.Rows J M) (Matches ρ (entries M))

def visit (a : Fin (K.orbits ρ).count) (v : H) : Dialogue F c w u (Answer H) :=
  letI := K.decideAbelian D
  letI := K.membership D
  if ha : IsMulCommutative (sectionGroup B U) then
    let Y := K.lifts D
    abelian D h fee hi (K.orbits ρ) Y a M v (next Y.action Y.kernel)
  else
    run D h fee main he (Job.ofFactor K ha ρ hb a v M) hi hj r hd hk (hs ha)

end GI.LogSquared.Wide.VisibleTable
end
