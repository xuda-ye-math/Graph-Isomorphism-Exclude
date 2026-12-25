module

public import GIReduce.Bound.LogSquared.Joined.Trial
public import GIReduce.Bound.LogSquared.Joined.Loop

@[expose] public section

/-!
# A pair of priced comparisons on a common packet

Each comparison pays an additional local fee for preparing the test and
decoding the reply. The next packet is rebuilt with a short generator list
even when the two replies are inconsistent.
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
    (first second : A.Packet B z₀ → Test R c w u work calls (A.Product B) ((s+n)+(s+n)))
    (fee : ℕ)

def round (z : A.Packet B z₀) :
    Dialogue R c w u (Sum (Option (A.Ready B z₀)) (A.Packet B z₀)) :=
  .charge fee (((first z).body).bind fun l =>
    .charge fee (((second z).body).bind fun v =>
      .done (Iteration.decision A B z₀ (z.turn l v))))

variable (z : A.Packet B z₀) (f : Inputs R c w u)

theorem round_price :
    (round A B z₀ first second fee z).localCost f ≤
      2 * (work + fee) ∧
    ((round A B z₀ first second fee z).requests f).length ≤
      2 * calls := by
  obtain ⟨hl,hk⟩ := (first z).price f
  obtain ⟨hr,hy⟩ := (second z).price f
  simp only [round, Query.localCost, Query.localCost_bind, Query.requests, Query.requests_bind,
    List.append_nil,List.length_append,add_zero]
  constructor <;> omega

variable [Finite G] [Finite Q] {Φ : ℝ} (J : A.Join B Φ)

theorem round_exact (hl : (first z).Exact (J.firstSet z.value))
    (hr : (second z).Exact (J.secondSet z.value))
    (hz : J.expanded z₀ ⊆ z.value.solutions)
    (hf : Checks f (round A B z₀ first second fee z)) :
    match (round A B z₀ first second fee z).run f with
    | .inl v => J.Concludes v
    | .inr t => J.expanded z₀ ⊆ t.value.solutions ∧ t.height < z.height := by
  simp only [Checks,round,Query.requests,Query.requests_bind,List.append_nil] at hf
  have hv := J.turn_advances z hz _ _
    (hl f (fun y hy => hf y (List.mem_append_left _ hy)))
    (hr f (fun y hy => hf y (List.mem_append_right _ hy)))
  simp only [round,Query.run,Query.run_bind]
  generalize z.turn _ _ = t at hv ⊢
  cases t <;> exact hv

end GI.LogSquared.Wide.Joined
end
