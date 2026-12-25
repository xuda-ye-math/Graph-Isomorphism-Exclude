module

public import GIReduce.Bound.LogSquared.Factors.Direct
public import GIReduce.Bound.LogSquared.OneSided.Alternating
public import GIReduce.Bound.LogSquared.VisibleTable.Merge

@[expose] public section

/-!
# Dispatch at an exposed nonabelian factor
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
    (hx : 1 < y.degree)

def dispatch : Dialogue F c w u (Answer H) :=
  match Factors.recognize (Joint.Section.ofJob D y).seed with
  | .letters hv e => OneSided.alternating D y hb hd hk ((Joint.Section.ofJob D y).seed.letters hv e)
      hx h r hs fee
  | .other ha => merge D h fee y hi hb main he ha

theorem dispatch_trace (e : OneSided.Envelope R d N) {W : ℕ} (hw : N ≤ W) (hn : y.n ≤ W^4) :
    let Q := dispatch D h fee main he y hi hb r hd hk hs hx
    Q.localCost f ≤ Labels.effort r W fee ∧ (Q.requests f).length ≤ Factors.calls r W ∧
      Compact s (Q.run f) ∧ (Compatible y.source (entries y.c) →
        Row.Rows (μ.comp D.embed).ker y.c → Checks f Q → Exact (Q.run f) y.solutions) := by
  dsimp only [dispatch]
  split
  · rename_i hv a _
    have ht := OneSided.alternating_trace D y hi hb hd hk ((Joint.Section.ofJob D y).seed.letters hv a)
      hx h r hs fee f e hw hn
    exact ⟨ht.1,ht.2.1.trans (le_max_left _ _),ht.2.2⟩
  rename_i ha _
  have ht := merge_trace D h fee f y hi hb main he ha
  have hy : y.degree ≤ W^4 := (y.p.count_le y.a).trans hn
  exact ⟨ht.1.le.trans (Nat.le_add_right _ _),ht.2.1.trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hy 2) _).trans (le_max_right _ _)),ht.2.2⟩

end GI.LogSquared.Wide.VisibleTable
end
