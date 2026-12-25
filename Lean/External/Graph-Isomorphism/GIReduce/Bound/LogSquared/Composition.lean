module

public import GIReduce.Bound.LogSquared.Passes

@[expose] public section

/-!
# Closing the two-pass accounting

Only the local bit cost of the second dialogue uses the entire record.
The continuing count comes separately from the smaller covering degree.
-/

namespace GI.LogSquared
open GI.Faithful GI.Bound
open GI.LogSquaredBudget (sum product power constant)

theorem nested {N d M u v : ℕ} {p : Monomial} (h : M ≤ p.eval (scale d) (N+2)) :
    LogSquaredBudget u v M d ≤
      LogSquaredBudget (u+(p.param+0)*v) (0+(p.size+2+1)*v) N d := by
  have hi : M ≤ LogSquaredBudget p.param p.size N d := by
    rw [LogSquaredBudget.scale]; exact h
  have hp : 2^(u*Nat.clog 2 (d+2)^2) ≤ LogSquaredBudget u 0 N d := by
    simp [LogSquaredBudget]
  exact product hp (power (sum hi (constant 2 N d)) v)

namespace Pass
variable {p : Parameters} {d a b c e f g k : ℕ}
    (T : Enumeration.Passes p d) (hd : 5 ≤ d)

def workA (p : Parameters) (a f g : ℕ) := a+(0+(f+(p.domains.length.param+0)*g))

def workB (p : Parameters) (b c g : ℕ) := b+(c+(0+(p.domains.length.size+2+1)*g))+1

theorem work (price : Priced T a b c e f g k) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hl : d < x.degree) (r : Quartic.Replies p x) :
    ((join T hd).expand x hs hl).localCost r ≤
      LogSquaredBudget (workA p a f g) (workB p b c g) x.degree d := by
  obtain ⟨hw,hc,cover⟩ := price.cut x hs hl (Query.induced (T.second hd x) r)
  have hn : (x.degree+2)^c ≤ LogSquaredBudget 0 c x.degree d := by simp [LogSquaredBudget]
  rw [join,Query.localCost_substitute]
  refine (Nat.add_le_add le_rfl (Query.map_sum_le _ _ _ ?_)).trans
    (sum hw (product (hc.trans hn) (le_refl (LogSquaredBudget
      (f+(p.domains.length.param+0)*g) (0+(p.domains.length.size+2+1)*g) x.degree d))))
  intro j hj
  rw [Enumeration.Passes.second,Query.reindex_cost]
  exact (price.whole j.val (cover j hj).2.1 _).1.trans (nested (cover j hj).2.2.1)

theorem priced (h : Priced T a b c e f g k) :
    (join T hd).Priced (workA p a f g) (workB p b c g) (c+e*k) :=
  fun x hs hl r => ⟨work T hd h x hs hl r,count T hd h x hs hl r,degree T hd h x hs hl r⟩

theorem closed (h : Priced T a b c e f g k) (ok : T.Correct)
    (D : Direct (cutoff p.domains)) (x : Faithful.Input d) :
    let result := ((join T hd).driver D (by omega)).solve x
    x.Good result.answer ∧
    result.tree.Branches (frame d).sc.P 0 (c+e*k) ∧
    result.tree.cost ≤ LogSquaredBudget (workA p a f g+D.fee)
      (workB p b c g+(c+e*k)+1+1+4*(2*(c+e*k))) x.degree d := by
  have large : 1 < d := by omega
  have bill := priced T hd h
  exact ⟨Expansion.correct D x (join T hd) large (correct T hd ok),
    (bill.tree D large x).1,bill.cost D large x⟩

end Pass
end GI.LogSquared
