module

public import GIReduce.Bound.LogSquared.Labels.Merge

@[expose] public section

/-!
# An alternating section on a nontrivial child orbit

Use the two natural columns at every order. Only the width estimate
uses short power. The count exponent is independent of d and the
order of the alternating group.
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
    (x : Job s H) (r : Rates) (hd : 5 ≤ d) (z : LettersFactor (Joint.Section.ofJob D x))
    (hx : 1 < x.degree) (hs : Factor.ShortPower x.B x.U N) (fee : ℕ) (f : Inputs F c w u)

def alternating : Dialogue F c w u (Answer H) :=
  merge h D x r ((by decide : 1 ≤ 5).trans hd) (columns z hd hx) (points z hd hx hs) fee

theorem widen {W : ℕ} (hw : N ≤ W) (hs : Factor.ShortPower x.B x.U N) :
    Factor.ShortPower x.B x.U W := by
  obtain ⟨T,i,a,b,m,hm,hl,e⟩ := hs
  exact ⟨T,i,a,b,m,hm,hl.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hw)),e⟩

theorem alternating_trace {W : ℕ} (hw : N ≤ W) (hn : x.n ≤ W^4) :
    let q := alternating h D x r hd z hx hs fee
    q.localCost f ≤ effort r W fee ∧ (q.requests f).length ≤ calls r W ∧
    Compact s (q.run f) ∧ (Compatible x.source (entries x.c) → Checks f q →
      Exact (q.run f) x.solutions) := by
  let h₁ := (by decide : 1 ≤ 5).trans hd
  have hp := bound h D x r h₁ (columns z hd hx) (points z hd hx hs) fee f hw hn
    (area z hd hx (h.fits.min.trans hw) (widen x hw hs) hn)
  exact ⟨hp.1,hp.2,compact h D x r h₁ (columns z hd hx) (points z hd hx hs) fee f,
    Labels.exact h D x r h₁ (columns z hd hx) (points z hd hx hs) fee f⟩

end GI.LogSquared.Wide.Labels
end
