module

public import GIReduce.LogSquared.Positions.TreePairs

@[expose] public section

/-!
# Local conditions on a frame tree with adaptive, repeated comparisons
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
variable {G I X : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}

/-- Keep the original mass and threshold after passing to any complement.
The row list may stop early. A batch can occur many times. -/
structure Plan (A : Named G I) [Fintype I] (X : Type) where
  roster : A.Catalogue
  u : I → ℕ
  c : I → ℕ
  passive : ℕ
  M : ℕ
  e : ℕ
  t : ℕ
  extra : ℕ
  pos : 0 < M
  fits : 2*e ≤ M
  cap : ∀ i, u i ≤ e
  active : X → Finset I
  dim : X → ℕ
  calls : X → List (Ticket A × List X)

namespace Plan
variable (P : Plan A X)

def exponent (J : Finset I) := P.passive + ∑ i ∈ J, P.c i
def weight (x : X) := P.dim x ^ 2 * 2^P.exponent (P.active x)
def amount (x : X) := ∑ i ∈ P.active x, P.u i
def rank (x : X) := depth P.u (P.active x) P.M
def schedule (x : X) := pairs P.u P.roster (P.active x) P.M P.t P.extra
def children (x : X) := (P.calls x).flatMap Prod.snd

structure Valid : Prop where
  stop : ∀ x, P.amount x ≤ P.M → P.calls x = []
  issued : ∀ x, ((P.calls x).map Prod.fst).Sublist (P.schedule x)
  delete : ∀ x q, q ∈ P.calls x → ∀ y ∈ q.2, P.active y = P.active x \ q.1.1
  squares : ∀ x q, q ∈ P.calls x →
    (q.2.map (fun y => P.dim y ^ 2)).sum ≤
      5 * P.dim x ^ 2 * 2^(∑ i ∈ q.1.1, P.c i)

variable {P} (h : P.Valid)
include h

theorem batch {x : X} {q : Ticket A × List X} (hqx : q ∈ P.calls x) :
    q.1.1 ⊆ P.active x ∧ P.M ≤ 2 * ∑ i ∈ q.1.1, P.u i ∧
    (∑ i ∈ q.1.1, P.u i) ≤ P.M + 4*P.t*P.e := by
  have ha : P.M < P.amount x := by
    by_contra! hn
    rw [h.stop x hn] at hqx
    contradiction
  have hb : q.1 ∈ P.schedule x :=
    (h.issued x).subset (List.mem_map.mpr ⟨q,hqx,rfl⟩)
  exact bounds _ _ _ _ P.fits (fun i _ => P.cap i) ha
    ((pairs_iff _ _ _ _ _ _ _ _ _).mp hb).1

theorem decreases {x y : X} (hy : y ∈ P.children x) : P.rank y < P.rank x := by
  obtain ⟨q,hq,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨hs,hd,_⟩ := batch h hq
  unfold rank
  rw [h.delete x q hq y hy]
  exact drop _ _ _ P.pos hs hd

end Plan

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

