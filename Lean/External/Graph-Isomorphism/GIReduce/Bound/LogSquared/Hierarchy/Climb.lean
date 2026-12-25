module

public import GIReduce.Table.Primitive.Hierarchy
public import GIReduce.Bound.LogSquared.Hierarchy.Pair

@[expose] public section

/-!
# Accumulating primitive matrices inside a transitive action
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

variable {ρ : RightAction H (Fin n)} (T : GI.Tables.Hierarchy ρ) (hn : n ≤ N) (M : Cells H n)

def climb : {n : ℕ} → {ρ : RightAction H (Fin n)} → GI.Tables.Hierarchy ρ →
    n ≤ N → Cells H n → Dialogue F c w u (Answer H)
  | _, _, .single _, _, z => .charge fee (.done (shrink D.base (z 0 0)))
  | _, _, .layer p hp _ upper, hn, z =>
    (matrix (pair D h fee main he r hd p hp hn z)).bind
      (climb upper (p.parent_count.trans hn))

theorem climb_trace (m : Meter) :
    Report f m s (T.visits * pairPrice m r N fee) (climb D h fee main he r hd T hn M)
      (Compatible ρ (entries M)) (Matches ρ (entries M)) := by
  induction T with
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
    let call := pair D h fee main he r hd p hp hn M
    have ht := pair_trace D h fee f main he r hd p hp hn M m
    have hu := ih (p.parent_count.trans hn) ((matrix call).run f)
    rw [climb,GI.Tables.Hierarchy.visits,Nat.add_mul]
    refine ⟨?_,?_,?_⟩
    · rw [Meter.bind]
      exact Nat.add_le_add (matrix_bound f call m (fun a b => (ht a b).1)) hu.1
    · rw [Query.run_bind]
      exact hu.2.1
    intro hc ok
    rw [check_bind] at ok
    have e := matrix_exact f call (p.table (entries M)) (fun a b => (ht a b).2.2 hc) ok.1
    have hy := hu.2.2 (by rw [e]; exact p.compatible hc) ok.2
    rw [Exact,e,p.solutions] at hy
    rw [Query.run_bind]
    exact hy


end GI.LogSquared.Wide.Hierarchy
end
