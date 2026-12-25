module

public import GIReduce.Bound.LogSquared.Factors.Dispatch

@[expose] public section

/-!
# One child needs only the aligned entry
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

open GI.Tables.Fixed.Joint
variable {S} (h : Labels.Margin S F c w u N) (main : GI.CFSG)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (y : Job s H)
    (f : Inputs F c w u)

def single : Answer H :=
  let A := Builder.aligned y
  let i : Fin A.degree := ⟨0,A.p.positive A.a⟩
  shrink D.base (A.restore D (A.restricted D i i))

theorem single_exact (hy : y.degree ≤ 1) (hc : Compatible y.source (entries y.c)) :
    Exact (single D y) y.solutions := by
  let A := Builder.aligned y
  let i : Fin A.degree := ⟨0,A.p.positive A.a⟩
  refine (shrink_exact _ _).trans (A.restore_exact D hc ?_)
  have hi (a : Fin A.degree) : a = i :=
    Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (a.isLt.trans_le hy)))
  ext g
  constructor
  · intro hg a
    rw [hi (A.action.act a g),hi a]
    exact hg
  intro hg
  have hz := hg i
  rw [hi (A.action.act i g)] at hz
  exact hz

variable (r : Rates) (hd : 5 ≤ d) (hs : Factor.ShortPower y.B y.U N) (fee : ℕ)

def run : Dialogue F c w u (Answer H) :=
  if hx : 1 < y.degree then dispatch D h main he y r hd hx hs fee
  else .charge fee (.done (single D y))

theorem run_trace {W : ℕ} (hw : N ≤ W) (hn : y.n ≤ W^4) :
    let Q := run D h main he y r hd hs fee
    Q.localCost f ≤ Labels.effort r W fee ∧ (Q.requests f).length ≤ calls r W ∧
      Compact s (Q.run f) ∧ (Compatible y.source (entries y.c) → Checks f Q →
        Exact (Q.run f) y.solutions) := by
  dsimp only [run]
  split
  · exact dispatch_trace D h main he y r hd _ hs fee f hw hn
  rename_i hx
  exact ⟨Nat.le_add_right _ _,Nat.zero_le _,shrink_compact _ _,
    fun hc _ => single_exact D y (Nat.le_of_not_gt hx) hc⟩


end GI.LogSquared.Wide.Factors
end
