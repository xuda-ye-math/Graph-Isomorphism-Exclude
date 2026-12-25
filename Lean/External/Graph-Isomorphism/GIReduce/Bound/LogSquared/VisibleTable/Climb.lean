module

public import GIReduce.Bound.LogSquared.Hierarchy.Solve
public import GIReduce.Bound.LogSquared.VisibleTable.Block

@[expose] public section

/-!
# All levels preserve the same denominator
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
open Series GI.Faithful.Ordinary.Table.Local
variable (hi : μ.ker ≤ D.embed.range)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k)
variable {ρ : RightAction H (Fin n)} (tree : GI.Tables.Hierarchy ρ)
    (hf : (μ.comp D.embed).ker ≤ ρ.toPerm.ker) (hn : n ≤ N) (M : Cells H n)

def climb : {n : ℕ} → {ρ : RightAction H (Fin n)} → GI.Tables.Hierarchy ρ →
    (μ.comp D.embed).ker ≤ ρ.toPerm.ker → n ≤ N → Cells H n → Dialogue F c w u (Answer H)
  | _, _, .single _, _, _, z => .charge fee (.done (shrink D.base (z 0 0)))
  | _, _, .layer p hp _ upper, hf, hn, z =>
    (matrix (pair D h fee hi main he r hd hk hf p hp hn z)).bind
      (climb upper (Row.parent_fixed p hf) (p.parent_count.trans hn))

theorem climb_trace (env : OneSided.Envelope R d N) (meter : Meter) :
    Report f meter s (tree.visits * Hierarchy.pairPrice meter r N fee) (climb D h fee hi main he r hd hk tree hf hn M)
      (Compatible ρ (entries M) ∧ Row.Rows (μ.comp D.embed).ker M) (Matches ρ (entries M)) := by
  induction tree with
  | single σ =>
    rw [climb,GI.Tables.Hierarchy.visits,Nat.one_mul]
    refine ⟨?_,shrink_compact _ _,fun _ _ => (shrink_exact _ _).trans ?_⟩
    · rw [Meter.charge,Meter.done,Nat.add_zero]
      exact Nat.le_add_right _ _
    change entries M 0 0 = _
    ext g
    constructor
    · intro hg i
      rw [Subsingleton.elim (σ.act i g) 0,Subsingleton.elim i 0]
      exact hg
    intro hg
    simpa only [Subsingleton.elim (σ.act 0 g) 0] using hg 0
  | layer p hp _ upper ih =>
    let call := pair D h fee hi main he r hd hk hf p hp hn M
    have ht := pair_trace D h fee f hi main he r hd hk hf p hp hn M env meter
    have hu := ih (Row.parent_fixed p hf) (p.parent_count.trans hn) ((matrix call).run f)
    rw [climb,GI.Tables.Hierarchy.visits,Nat.add_mul]
    refine ⟨?_,?_,?_⟩
    · rw [Meter.bind]
      exact Nat.add_le_add (matrix_bound f call meter (fun a b => (ht a b).1)) hu.1
    · rw [Query.run_bind]
      exact hu.2.1
    intro hc ok
    rw [check_bind] at ok
    have e := matrix_exact f call (p.table (entries M)) (fun a b => (ht a b).2.2 hc) ok.1
    have hy := hu.2.2 (by
      unfold Row.Rows
      rw [e]
      exact ⟨p.compatible hc.1,hc.2.layer p hf⟩) ok.2
    rw [Exact,e,p.solutions] at hy
    rw [Query.run_bind]
    exact hy

end GI.LogSquared.Wide.VisibleTable
end
