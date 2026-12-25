module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Round

@[expose] public section

/-!
# The bounded search for a common fixed point

The initial comparison on independent covers supplies a compressed paired
coset or certifies emptiness. The loop then uses two comparisons per rank,
including the final rank zero test. Its fuel is fixed before seeing any
answer. Only soundness uses the strict decrease on nonterminal turns.
-/

namespace GI.Faithful.Linked.Iteration

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n a e : ℕ}
    {x : Presented d m s k n G Q} {j i : Internal d} {R : Frame j} {F : Frame i}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    (A B : x.Side) (u : Perm n)

def fuel (s n : ℕ) := ((s+n)+(s+n))^2 + 1

def count (s n : ℕ) := 1 + fuel s n * 2

variable [DecidableEq Q]
    (initial : Trial F a (A.Product B) ((s+n)+(s+n)))
    (first second : A.Packet B u → Trial F a (A.Product B) ((s+n)+(s+n)))
    (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d) (fee : ℕ)

def fixed : R.ShortProgram c (Option (A.Ready B u)) :=
  .charge fee ((initial.solve ord scope U T).bind fun v =>
    match A.accept B u v with
    | none => .done none
    | some z => loop (round A B u first second ord scope U T fee) none (fuel s n) z)

variable (f : R.ShortAnswers c)

theorem fixed_price (hd : 5 ≤ d) (hp : T.Priced) :
    (fixed A B u initial first second ord scope U T fee).localCost f ≤
      count s n * ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure + fee) ∧
    ((fixed A B u initial first second ord scope U T fee).requests f).length ≤
      count s n * (Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := initial.priced ord scope U T f hd hp
  simp only [fixed, Query.localCost, Query.localCost_bind, Query.requests, Query.requests_bind,
    List.length_append, count,add_mul,one_mul,Nat.mul_assoc]
  cases A.accept B u ((initial.solve ord scope U T).run f) with
  | none =>
    simp only [Query.localCost,Query.requests,List.length_nil,add_zero]
    constructor <;> omega
  | some z =>
    obtain ⟨h₁,h₂⟩ := loop_priced (round A B u first second ord scope U T fee) none
      (fun t g => round_price A B u first second ord scope U T fee t g hd hp) (fuel s n) z f
    simp only
    constructor <;> omega

variable [Finite G] [Finite Q] {Φ : ℝ} (J : A.Join B Φ)

theorem fixed_exact (hi : initial.Exact (A.equality B u))
    (hl : ∀ z, (first z).Exact (J.firstSet z.value))
    (hr : ∀ z, (second z).Exact (J.secondSet z.value))
    (ht : T.Correct) (hp : T.Priced)
    (hf : ValidShort f (fixed A B u initial first second ord scope U T fee)) :
    J.Concludes ((fixed A B u initial first second ord scope U T fee).run f) := by
  simp only [ValidShort,fixed,Query.requests,Query.requests_bind] at hf
  have hv := initial.solve_exact ord scope U T f hi ht hp
    (fun y hy => hf y (List.mem_append_left _ hy))
  simp only [fixed,Query.run,Query.run_bind]
  cases he : (initial.solve ord scope U T).run f with
  | none =>
    rw [he] at hv
    change ∅ = A.equality B u at hv
    change J.expanded u = ∅
    exact Set.eq_empty_of_subset_empty (hv.symm ▸
      (show J.expanded u ⊆ A.equality B u from fun _ hx => hx.2.2))
  | some w =>
    rw [he] at hv hf
    change w.solutions = A.equality B u at hv
    rw [A.accept_some B u w hv.subset] at hf ⊢
    apply loop_exact _ none (fun z : A.Packet B u => J.expanded u ⊆ z.value.solutions)
      J.Concludes Packet.height
      (fun t h g hg => by
        have hstep := round_exact A B u first second ord scope U T fee t g J (hl t) (hr t) ht hp h hg
        generalize (round A B u first second ord scope U T fee t).run g = y at hstep ⊢
        cases y <;> exact hstep)
    · rw [A.packet_eq]
      apply Set.Subset.trans _ (A.extensive B u _ hv.subset)
      rw [hv]
      exact fun _ hx => hx.2.2
    · exact Nat.lt_succ_of_le (A.rank_le B _)
    exact fun y hy => hf y (List.mem_append_right _ hy)

end GI.Faithful.Linked.Iteration
