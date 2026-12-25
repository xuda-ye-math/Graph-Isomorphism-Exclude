module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Orbits
public import GIReduce.Bound.LogSquared.VisibleTable.Conjoin

@[expose] public section

/-!
# Solving a complete orbit in the original ambient scope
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
open Series
variable (hi : μ.ker ≤ D.embed.range) (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k)
    (x : Tables.Input H) (hv : Visible (μ.comp D.embed) x) (hn : x.rows ≤ N)

def orbit (i : Fin x.rows) : Dialogue F c w u (Answer H) :=
  .charge fee (climb D h fee hi main he r hd hk (x.hierarchy D.base i)
    (Row.orbit_fixed D.base x hv i) ((Forest.orbit_le D.base x i).trans hn) (x.orbit D.base i).cell)

theorem orbit_trace (env : OneSided.Envelope R d N) (meter : Meter) (i : Fin x.rows) :
    Report f meter s (Hierarchy.orbitPrice meter r N fee) (orbit D h fee hi main he r hd hk x hv hn i)
      True (x.orbit D.base i).solutions := by
  have hrow := (Forest.orbit_le D.base x i).trans hn
  have ht := climb_trace D h fee f hi main he r hd hk (x.hierarchy D.base i)
    (Row.orbit_fixed D.base x hv i) hrow (x.orbit D.base i).cell env meter
  have hb := (x.hierarchy D.base i).visits_le.trans (Nat.pow_le_pow_left hrow 3)
  refine ⟨?_,ht.2.1,fun _ => ht.2.2 ⟨(x.orbit D.base i).compatible,Row.orbit_rows D.base x hv i⟩⟩
  rw [orbit,Meter.charge]
  exact Nat.add_le_add_left (ht.1.trans (Nat.mul_le_mul_right _ hb)) _

end GI.LogSquared.Wide.VisibleTable
end
