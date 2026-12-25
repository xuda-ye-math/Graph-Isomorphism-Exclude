module

public import GIReduce.Bound.LogSquared.Joined.Round

@[expose] public section

/-!
# The bounded search for a common fixed point

The initial comparison on independent covers supplies a compressed paired
coset or certifies emptiness. The loop then uses two comparisons per rank,
including the final rank zero test. Its fuel is fixed before seeing any
answer. Only soundness uses the strict decrease on nonterminal turns.
-/


noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

open Presented.Side
variable {m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side) (z₀ : Perm n)
variable [DecidableEq Q]
    (initial : Test R c w u work calls (A.Product B) ((s+n)+(s+n)))
    (first second : A.Packet B z₀ → Test R c w u work calls (A.Product B) ((s+n)+(s+n)))
    (fee : ℕ)

def fixed : Dialogue R c w u (Option (A.Ready B z₀)) :=
  .charge fee ((initial.body).bind fun v =>
    match A.accept B z₀ v with
    | none => .done none
    | some z => loop (round A B z₀ first second fee) none (Iteration.fuel s n) z)

variable (f : Inputs R c w u)

theorem fixed_price :
    (fixed A B z₀ initial first second fee).localCost f ≤
      Iteration.count s n * (work + fee) ∧
    ((fixed A B z₀ initial first second fee).requests f).length ≤
      Iteration.count s n * calls := by
  obtain ⟨hw,hc⟩ := initial.price f
  simp only [fixed, Query.localCost, Query.localCost_bind, Query.requests, Query.requests_bind,
    List.length_append, Iteration.count,add_mul,one_mul,Nat.mul_assoc]
  cases A.accept B z₀ ((initial.body).run f) with
  | none =>
    simp only [Query.localCost,Query.requests,List.length_nil,add_zero]
    constructor <;> omega
  | some z =>
    obtain ⟨h₁,h₂⟩ := loop_priced (round A B z₀ first second fee) none
      (fun t g => round_price A B z₀ first second fee t g) (Iteration.fuel s n) z f
    simp only
    constructor <;> omega

variable [Finite G] [Finite Q] {Φ : ℝ} (J : A.Join B Φ)

theorem fixed_exact (hi : initial.Exact (A.equality B z₀))
    (hl : ∀ z, (first z).Exact (J.firstSet z.value))
    (hr : ∀ z, (second z).Exact (J.secondSet z.value))
    (hf : Checks f (fixed A B z₀ initial first second fee)) :
    J.Concludes ((fixed A B z₀ initial first second fee).run f) := by
  simp only [Checks,fixed,Query.requests,Query.requests_bind] at hf
  have hv := hi f
    (fun y hy => hf y (List.mem_append_left _ hy))
  simp only [fixed,Query.run,Query.run_bind]
  cases he : (initial.body).run f with
  | none =>
    rw [he] at hv
    change ∅ = A.equality B z₀ at hv
    change J.expanded z₀ = ∅
    exact Set.eq_empty_of_subset_empty (hv.symm ▸
      (show J.expanded z₀ ⊆ A.equality B z₀ from fun _ hx => hx.2.2))
  | some w =>
    rw [he] at hv hf
    change w.solutions = A.equality B z₀ at hv
    rw [A.accept_some B z₀ w hv.subset] at hf ⊢
    apply loop_exact _ none (fun z : A.Packet B z₀ => J.expanded z₀ ⊆ z.value.solutions)
      J.Concludes Packet.height
      (fun t h g hg => by
        have hstep := round_exact A B z₀ first second fee t g J (hl t) (hr t) h hg
        generalize (round A B z₀ first second fee t).run g = y at hstep ⊢
        cases y <;> exact hstep)
    · rw [A.packet_eq]
      apply Set.Subset.trans _ (A.extensive B z₀ _ hv.subset)
      rw [hv]
      exact fun _ hx => hx.2.2
    · exact Nat.lt_succ_of_le (A.rank_le B _)
    exact fun y hy => hf y (List.mem_append_right _ hy)

end GI.LogSquared.Wide.Joined
end
