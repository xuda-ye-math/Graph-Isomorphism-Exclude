module

public import GIReduce.Bound.LogSquared.Factors.Recognize

@[expose] public section

/-!
# One nonabelian merge for either type of simple seed

The exposed permutation group determines the branch. No oracle for
the factor type, the letter action or the active copies is supplied.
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
    (y : Job s H) (r : Rates) (hd : 5 ≤ d) (hx : 1 < y.degree)
    (hs : Factor.ShortPower y.B y.U N) (fee : ℕ) (f : Inputs F c w u)

def dispatch : Dialogue F c w u (Answer H) :=
  match recognize (Joint.Section.ofJob D y).seed with
  | .letters hv e => Labels.alternating h D y r hd ((Joint.Section.ofJob D y).seed.letters hv e)
      hx hs fee
  | .other ha => merge D h main he y ha fee

def calls (r : Rates) (N : ℕ) := max (Labels.calls r N) ((N^4 + 2)^route)

theorem dispatch_trace {W : ℕ} (hw : N ≤ W) (hn : y.n ≤ W^4) :
    let Q := dispatch D h main he y r hd hx hs fee
    Q.localCost f ≤ Labels.effort r W fee ∧ (Q.requests f).length ≤ calls r W ∧
      Compact s (Q.run f) ∧ (Compatible y.source (entries y.c) → Checks f Q →
        Exact (Q.run f) y.solutions) := by
  dsimp only [dispatch]
  split
  · rename_i hv e _
    have ht := Labels.alternating_trace h D y r hd ((Joint.Section.ofJob D y).seed.letters hv e)
      hx hs fee f hw hn
    exact ⟨ht.1,ht.2.1.trans (le_max_left _ _),ht.2.2⟩
  rename_i ha _
  have ht := merge_trace D h main he y ha f fee
  have hy : y.degree ≤ W^4 := (y.p.count_le y.a).trans hn
  exact ⟨ht.1.le.trans (Nat.le_add_right _ _),ht.2.1.trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hy 2) _).trans (le_max_right _ _)),ht.2.2⟩


end GI.LogSquared.Wide.Factors
end
