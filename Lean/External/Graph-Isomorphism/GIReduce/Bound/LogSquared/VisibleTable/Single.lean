module

public import GIReduce.Bound.LogSquared.VisibleTable.Dispatch

@[expose] public section

/-!
# One child needs no comparison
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
open GI.Tables.Fixed.Joint
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (y : Job s H) (hi : μ.ker ≤ D.embed.range) (hb : (μ.comp D.embed).ker ≤ y.B)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k) (hs : Factor.ShortPower y.B y.U N)

def run : Dialogue F c w u (Answer H) :=
  if hx : 1 < y.degree then dispatch D h fee main he y hi hb r hd hk hs hx
  else .charge fee (.done (Factors.single D y))

theorem run_trace (e : OneSided.Envelope R d N) {W : ℕ} (hw : N ≤ W) (hn : y.n ≤ W^4) :
    let Q := run D h fee main he y hi hb r hd hk hs
    Q.localCost f ≤ Labels.effort r W fee ∧ (Q.requests f).length ≤ Factors.calls r W ∧
      Compact s (Q.run f) ∧ (Compatible y.source (entries y.c) →
        Row.Rows (μ.comp D.embed).ker y.c → Checks f Q → Exact (Q.run f) y.solutions) := by
  dsimp only [run]
  split
  · exact dispatch_trace D h fee f main he y hi hb r hd hk hs _ e hw hn
  rename_i hx
  exact ⟨Nat.le_add_right _ _,Nat.zero_le _,shrink_compact _ _,
    fun hc _ _ => Factors.single_exact D y (Nat.le_of_not_gt hx) hc⟩

end GI.LogSquared.Wide.VisibleTable
end
