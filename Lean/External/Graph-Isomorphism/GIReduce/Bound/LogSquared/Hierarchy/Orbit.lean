module

public import GIReduce.Table.Fixed.Direct
public import GIReduce.Bound.LogSquared.Hierarchy.Conjoin

@[expose] public section

/-!
# The orbit of an arbitrary input row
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

def orbit (i : Fin x.rows) : Dialogue F c w u (Answer G) :=
  .charge fee (climb (Scope.self R) h fee main he r hd (x.hierarchy R i)
    ((Forest.orbit_le R x i).trans hn) (x.orbit R i).cell)

def orbitPrice (m : Meter) (r : Rates) (N fee : ℕ) :=
  m.read fee 0 + N^3 * pairPrice m r N fee

theorem orbit_trace (m : Meter) (i : Fin x.rows) :
    Report f m s (orbitPrice m r N fee) (orbit h fee main he r hd x hn i)
      True (x.orbit R i).solutions := by
  have hrow := (Forest.orbit_le R x i).trans hn
  have ht := climb_trace (Scope.self R) h fee f main he r hd (x.hierarchy R i) hrow
    (x.orbit R i).cell m
  have hb := (x.hierarchy R i).visits_le.trans (Nat.pow_le_pow_left hrow 3)
  refine ⟨?_,ht.2.1,fun _ => ht.2.2 (x.orbit R i).compatible⟩
  rw [orbit,Meter.charge]
  exact Nat.add_le_add_left (ht.1.trans (Nat.mul_le_mul_right _ hb)) _


end GI.LogSquared.Wide.Hierarchy
end
