module

public import GIReduce.Bound.LogSquared.Labels.Alternating
public import GIReduce.Bound.LogSquared.OneSided.Basis

@[expose] public section

/-!
# The alternating merge descends through the joint action
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Decode
variable (D : Scope R H) (y : Job s H) (hi : μ.ker ≤ D.embed.range)
    (hb : (μ.comp D.embed).ker ≤ y.B)
    (hd : 5 ≤ d) (hk : d ≤ k) (z : LettersFactor (Joint.Section.ofJob D y))
    (hx : 1 < y.degree)
    {T : Hint d R μ} (h : TerminalEntry.Gateway T F c w u N) (r : Rates)
    (hs : Factor.ShortPower y.B y.U N) (fee : ℕ) (f : Inputs F c w u)

def alternating : Dialogue F c w u (Answer H) :=
  let a := Builder.aligned y
  .charge fee ((compare h (a.nested D) r ((by decide : 1 ≤ 5).trans (hd.trans hk))
    (Labels.columns z (hd.trans hk) hx)
    (VisibleTable.extra_bound z (hd.trans hk) hx (VisibleTable.quotient D y hb T.bounded))
    (VisibleTable.columns D y hb T.bounded z hd hk hx hs) (a.restricted D) fee).bind
    fun b => .done (shrink D.base (a.restore D b)))

include hi in
theorem alternating_trace (e : Envelope R d N) {W : ℕ} (hw : N ≤ W) (hn : y.n ≤ W^4) :
    let q := alternating D y hb hd hk z hx h r hs fee
    q.localCost f ≤ Labels.effort r W fee ∧ (q.requests f).length ≤ Labels.calls r W ∧
    Compact s (q.run f) ∧ (Compatible y.source (entries y.c) →
      Row.Rows (μ.comp D.embed).ker y.c → Checks f q → Exact (q.run f) y.solutions) := by
  let a := Builder.aligned y
  let Z := Labels.columns z (hd.trans hk) hx
  have hg := VisibleTable.extra_bound z (hd.trans hk) hx (VisibleTable.quotient D y hb T.bounded)
  have hz := VisibleTable.columns D y hb T.bounded z hd hk hx hs
  have h₁ := (by decide : 1 ≤ 5).trans (hd.trans hk)
  have hp := (Nat.le_self_pow (by decide : 2 ≠ 0) (Labels.allowance d N)).trans e.square
  have hZ : Z.n ≤ N := hz.trans hp
  have hbasis := basis D y Z e hZ r hw hn
    (Labels.area z (hd.trans hk) hx (e.min.trans hw) (Labels.widen y hw hs) hn)
  have ht := compare_priced h (a.nested D) r h₁ Z hg hz (a.restricted D) fee f hbasis
  simp only [alternating,Query.localCost,Query.localCost_bind,add_zero,
    Checks,Query.requests,Query.requests_bind,List.append_nil,Query.run,Query.run_bind]
  refine ⟨Nat.add_le_add_left ht.1 _,ht.2,shrink_compact _ _,
    fun hc hv ok => (shrink_exact _ _).trans ?_⟩
  exact a.restore_exact D hc (compare_exact h (a.nested D) r h₁ Z hg hz (a.restricted D)
    fee f (Joint.Section.ofJob D y).transitive (a.compatible D hc)
    (inner D y hi hb T.bounded hd hk z hx r hc hv) ok)

end GI.LogSquared.Wide.OneSided
end
