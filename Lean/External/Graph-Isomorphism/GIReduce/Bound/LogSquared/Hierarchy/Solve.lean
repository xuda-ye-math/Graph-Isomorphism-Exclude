module

public import GIReduce.Bound.LogSquared.Hierarchy.Orbit

@[expose] public section

/-!
# A compatible table with no restriction on the row action
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Hierarchy
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.Series
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open GI.ChiefStep
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d)

variable (x : Tables.Input G) (hn : x.rows ≤ N)

def solve := conjoin (Scope.self R) h fee (orbit h fee main he r hd x hn)

def price (m : Meter) (r : Rates) (N fee : ℕ) :=
  N * orbitPrice m r N fee + m.read ((N+1)*fee) N

theorem solve_trace (m : Meter) :
    Report f m s (price m r N fee) (solve h fee main he r hd x hn) True x.solutions := by
  have ht := conjoin_trace (Scope.self R) h fee f _ m (orbit_trace h fee f main he r hd x hn m)
  refine ⟨?_,ht.2.1,fun _ ok => (ht.2.2 trivial ok).trans ?_⟩
  · refine ht.1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) ?_)
    cases m
    · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
    exact hn
  ext g
  exact x.all_orbits R g


end GI.LogSquared.Wide.Hierarchy
end
