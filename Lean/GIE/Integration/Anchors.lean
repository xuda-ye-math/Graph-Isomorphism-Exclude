module

public import GIE.Anchors.Price

@[expose] public section

/-! # Full isomorphism sets from short spanning tuples

The two orders are independent. The input contains only t, the length
limit and the adjacency lists. Searching for both tuples, decoding the
trial indices and returning both groups are included in the price. -/

namespace GIE

open GI GI.LogSquared.Feedback GIE.Anchors

def AnchorBound (p : RAM.Program) (a c : ℕ) : Prop :=
  ∀ (n t k r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (w : Bits),
    5 ≤ t → r ≤ n → s ≤ n → PairEncoding G H w →
    ∃ z : GIE.FullReply r s,
      RAM.RunsIn p (Anchors.encode t k w) ((reply r s).put z) (Anchors.budget a c n t k) ∧
      (Spans G t k → GIE.Correct G H z.1 ∧ GeneratesAut G z.2.1 ∧ Describes G H z) ∧
      (Spans H t k → GeneratesAut H z.2.2)

theorem anchors_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a c : ℕ), AnchorBound p a c := by
  obtain ⟨S,h⟩ := subsets_service classification
  obtain ⟨p,a,c,w⟩ := standalone (k := 0) (N := Problem.size) (d := Problem.t)
    (x := Problem.input) (y := fun q => q.output S) (Problem.implementation h)
    (fun q => q.fits.1)
  refine ⟨p,a+c,9*c,?_⟩
  rintro n t k r s G H _ ht hr hs ⟨x,y,hx,hy,rfl⟩
  let q : Problem := ⟨⟨r,s,G,H,x,y,hx,hy⟩,t,k,ht⟩
  have v : LogSquaredBudget a c q.size t ≤ Anchors.budget (a+c) (9*c) q.data.order t k :=
    Anchors.convert a c (Nat.le_add_right ..)
  exact ⟨q.answer S,(w q).mono (v.trans (budget_mono (max_le hr hs))),
    fun e => ⟨q.accepts S e,q.first S e,describes (q.accepts S e) (q.first S e)⟩,
    fun e => q.second S e⟩

/-- Corollary 4.5. A tuple in the first graph suffices for all cross
isomorphisms. The second hypothesis is needed only for its own group. -/
theorem AnchorBound.roots {p : RAM.Program} {a c : ℕ} (v : AnchorBound p a c)
    {n t k r s : ℕ} {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)} {w : Bits}
    (ht : 5 ≤ t) (hr : r ≤ n) (hs : s ≤ n) (e : PairEncoding G H w)
    (h : Roots G t k) :
    ∃ z : GIE.FullReply r s, GIE.Correct G H z.1 ∧ Describes G H z ∧
      GeneratesAut G z.2.1 ∧ (Roots H t k → GIE.FullCorrect G H z) ∧
      RAM.RunsIn p (Anchors.encode t k w) ((reply r s).put z) (Anchors.budget a c n t k) := by
  obtain ⟨z,r,x,y⟩ := v n t k _ _ G H w ht hr hs e
  obtain ⟨g,u,b⟩ := x h.spans
  exact ⟨z,g,b,u,fun l => ⟨g,u,y l.spans⟩,r⟩

end GIE
