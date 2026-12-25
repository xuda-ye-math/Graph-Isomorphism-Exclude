module

public import GIReduce.Bound.LogSquared.Series.Branch
public import GIReduce.Table.Fixed.Price

@[expose] public section

/-!
# Visiting one parent pair under a bound on simple multiplicities
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

abbrev Solver (F : Frame j) (c : Rules) (w u : ℕ) (B : Subgroup H) :=
  {n : ℕ} → (ρ : RightAction H (Fin n)) → B ≤ ρ.toPerm.ker →
    Cells H n → Dialogue F c w u (Answer H)

def Report (m : Meter) (s limit : ℕ) (q : Dialogue F c w u (Answer H))
    (pre : Prop) (goal : Set H) : Prop :=
  m.cost f q ≤ limit ∧ Compact s (q.run f) ∧ (pre → Checks f q → Exact (q.run f) goal)

def Metered (m : Meter) (s W A i b : ℕ) {B : Subgroup H} (next : Solver F c w u B) : Prop :=
  ∀ {n} (ρ : RightAction H (Fin n)) (hb : B ≤ ρ.toPerm.ker) (M : Cells H n),
    1 ≤ n → n ≤ W^4 → Report f m s (charge A n i b) (next ρ hb M)
      (Compatible ρ (entries M)) (Matches ρ (entries M))

open GI.ChiefStep
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) {B U : Subgroup H} [B.Normal] [U.Normal]
    (K : Factor s B U)
    (hs : ¬ IsMulCommutative (sectionGroup B U) → Factor.ShortPower B U N)
    (next : Solver F c w u U) (hb : B ≤ ρ.toPerm.ker) (M : Cells H n)

def visit (a : Fin (K.orbits ρ).count) (v : H) : Dialogue F c w u (Answer H) :=
  letI := K.decideAbelian D
  letI := K.membership D
  if ha : IsMulCommutative (sectionGroup B U) then
    let L := K.lifts D
    abelian D h fee (K.orbits ρ) L a M v (next L.action L.kernel)
  else
    Factors.run D h main he (Job.ofFactor K ha ρ hb a v M) r hd (hs ha) fee


end GI.LogSquared.Wide.Series
end
