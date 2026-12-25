module

public import GIReduce.LogSquared.Positions.TreePassiveCensus

@[expose] public section

/-!
# Induction across products using the actual executed event list
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels

/-- A record checks only the changes of product. Complementary descent and
its repeated visits are computed by the frame recursion itself. -/
inductive Recorded (main : CFSG) (E : ℕ) : ℕ → Census → Prop
  | terminal {k q d w : ℕ} (hd : 0 < d) (hw : d^2 ≤ w) :
      Recorded main E k ⟨q,w,[d]⟩
  | tree {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
      {U : Envelope Y} {S : Supply p Y z U} {v : Instance p Y z}
      (h : U.Allows v) (s : 0 < v.d → S.State v)
      (x : Execution v) (actual : x = descendTree main S v h s)
      (ht : v.Tuned) {k q a : ℕ} (hq : v.area ≤ q) (N : Changes p Y z)
      (transfer : ∀ e ∈ x.log.events,
        ((e.next (changes N)).map Bill.weight).sum ≤ 2^E * e.atNode.weight a)
      (contract : ∀ e ∈ x.log.events, ∀ c ∈ e.children N, 2*c.mass ≤ q)
      (run : ∀ e ∈ x.log.events, ∀ c ∈ e.children N, Recorded main E k c) :
      Recorded main E (k+1) ⟨q,v.weight a,x.log.events.flatMap (Event.dims N)⟩

variable {main : CFSG} {E k : ℕ} {c : Census}

theorem Recorded.total (h : Recorded main E k c) :
    squares c.dimensions ≤ 2^reserve Test.familyCap E k c.mass * c.weight := by
  induction h with
  | terminal hd hw =>
    rw [squares,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact hw.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  | tree h s x actual ht hq N transfer contract run ih =>
    rw [census_cost]
    refine x.advance _ (changes N) ht hq transfer ?_ ?_
    · intro e he w hw
      rw [Event.bills] at hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
      exact contract e he t ht
    · intro e he w hw
      rw [Event.bills] at hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
      exact ih e he t ht

end Passive

end Mixed
end GI.LogSquared.Positions
end

