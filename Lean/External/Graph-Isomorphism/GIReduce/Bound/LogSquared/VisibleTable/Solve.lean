module

public import GIReduce.Bound.LogSquared.VisibleTable.Orbit

@[expose] public section

/-!
# A visible table on any subgroup containing the kernel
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

def solve := conjoin D h fee hi (orbit D h fee hi main he r hd hk x hv hn)

theorem solve_trace (env : OneSided.Envelope R d N) (meter : Meter) :
    Report f meter s (Hierarchy.price meter r N fee)
      (solve D h fee hi main he r hd hk x hv hn) True x.solutions := by
  have ht := conjoin_trace D h fee f hi _ meter
    (orbit_trace D h fee f hi main he r hd hk x hv hn env meter)
    (fun i => (Row.orbit_rows D.base x hv i).matches (Row.orbit_fixed D.base x hv i))
  refine ⟨?_,ht.2.1,fun _ ok => (ht.2.2 trivial ok).trans ?_⟩
  · refine ht.1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) ?_)
    cases meter
    · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
    exact hn
  ext g
  exact x.all_orbits D.base g

end GI.LogSquared.Wide.VisibleTable
end
