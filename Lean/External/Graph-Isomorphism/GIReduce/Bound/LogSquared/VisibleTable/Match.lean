module

public import GIReduce.Bound.LogSquared.Hierarchy.Origin
public import GIReduce.Bound.LogSquared.VisibleTable.Solve

@[expose] public section

/-!
# Installing visible matching with independent work and request allowances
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

open Track
variable (env : OneSided.Envelope R d N) {work calls : ℕ}
    (hw : Hierarchy.price .work r N fee ≤ work) (hq : Hierarchy.price .calls r N fee ≤ calls)

include env hw hq in
def matched : Focused.Match F c w u work calls s x where
  body := solve D h fee hi main he r hd hk x hv hn
  exact f ok :=
    let z := solve_trace D h fee f hi main he r hd hk x hv hn env .work
    ⟨z.2.2 trivial ok,z.2.1⟩
  priced f := ⟨(solve_trace D h fee f hi main he r hd hk x hv hn env .work).1.trans hw,
    (solve_trace D h fee f hi main he r hd hk x hv hn env .calls).1.trans hq⟩

end GI.LogSquared.Wide.VisibleTable
end
