module

public import GIReduce.Bound.LogSquared.Labels.Basis

@[expose] public section

/-!
# Returning the solutions of one aligned merge

Compare inside the parent stabilizer, translate the coset back and
sift it in the original action. Costs hold on arbitrary replies.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

open GI.Tables.Fixed GI.Tables.Fixed.Joint
variable {S} (h : Margin S F c w u N) {H : Type} [Group H] (D : Scope R H)
    (x : Job s H) (r : Rates) (hd : 1 ≤ d) (z : (Joint.Section.ofJob D x).Labels)
    (hz : z.extra.degree ≤ allowance d N) (fee : ℕ) (f : Inputs F c w u)

def merge : Dialogue F c w u (Answer H) :=
  .charge fee ((compare h ((Builder.aligned x).nested D) r hd z hz
    ((Builder.aligned x).restricted D) fee).bind fun b =>
      .done (shrink D.base ((Builder.aligned x).restore D b)))

theorem compact : Compact s ((merge h D x r hd z hz fee).run f) := by
  rw [merge,Query.run,Query.run_bind,Query.run]
  exact shrink_compact _ _

theorem exact (hc : Compatible x.source (entries x.c))
    (ok : Checks f (merge h D x r hd z hz fee)) :
    Exact ((merge h D x r hd z hz fee).run f) x.solutions := by
  rw [Checks,merge,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at ok
  rw [merge,Query.run,Query.run_bind,Query.run]
  refine (shrink_exact _ _).trans ?_
  exact (Builder.aligned x).restore_exact D hc (correct h _ r hd z hz _ fee f
    (Joint.Section.ofJob D x).transitive ((Builder.aligned x).compatible D hc) ok)

def calls (r : Rates) (N : ℕ) := (N^basisPower r)^41

def effort (r : Rates) (N fee : ℕ) := fee + (fee + ((N^basisPower r)^43 + calls r N*fee))

theorem bound {W : ℕ} (hw : N ≤ W) (hn : x.n ≤ W^4) (ha : Label.allowance z.m z.width ≤ W^Joint.exponent) :
    let q := merge h D x r hd z hz fee
    q.localCost f ≤ effort r W fee ∧ (q.requests f).length ≤ calls r W := by
  have hp := (Nat.le_self_pow (by decide : 2 ≠ 0) (allowance d N)).trans h.square
  have hb := basis S D x z h.fits (hz.trans hp) r hw hn ha
  have ht := priced h ((Builder.aligned x).nested D) r hd z hz
    ((Builder.aligned x).restricted D) fee f hb
  simp only [merge,Query.localCost,Query.localCost_bind,Query.requests,Query.requests_bind,
    List.append_nil,add_zero]
  exact ⟨Nat.add_le_add_left ht.1 _,ht.2⟩

end GI.LogSquared.Wide.Labels
end
