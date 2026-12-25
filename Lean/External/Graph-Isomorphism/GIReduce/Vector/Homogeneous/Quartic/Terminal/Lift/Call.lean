module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Packet

@[expose] public section

/-!
# One ambient query per table request

The guard is total on every call. The table solver sends one block
and the empty auxiliary group on every trace, so its requests always
pass the guard. No access to the quotient is required by the decoder.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables GI.Bound

variable {G H L : Type} [Group G] [Group H] [Group L] {k s d n n' : ℕ}
    {r r' : Rates} (R : Numbered k s G) (T : Numbered k s H) (i : G →* H)

theorem pair (hk : 1 ≤ k) (a b : GeneratorCoset G) :
    rebase i (Pair.request hk a b).overBase =
      (Pair.request hk (a.project i) (b.project i)).overBase := by
  simp only [rebase, WreathRequest.overBase, Pair.request, GeneratorCoset.project, List.map_map]
  rfl

variable (w : Call d r n' G k)

def ambient (i : G →* H) (w : Call d r n' G k) (h : w.val.extra.degree = 0) :
    Call d r' n H k where
  val := rebase i w.val
  small := ⟨w.small.blocks, w.small.extra⟩
  degree := h.le.trans (Nat.zero_le _)

def resolve (r' : Rates) (n : ℕ) (w : Call d r n' G k) :
    Dialogue d r' n H k w.val.Reply :=
  if h : w.val.problem.q = 1 ∧ w.val.extra.degree = 0 then
    .charge (charge R T i w.val r.operation) <|
      .ask (ambient i w h.2) fun z => .done (recover R T i w.val z)
  else .done none

variable (f : ∀ u : Call d r' n H k, u.val.Reply)

theorem valid (μ : H →* L) (hi : Function.Injective i) (hf : μ.ker ≤ i.range)
    (h : w.val.problem.q = 1 ∧ w.val.extra.degree = 0)
    (hg : ∀ u ∈ (resolve R T i r' n w).requests f, Projected s μ u.val (f u)) :
    Projected s (μ.comp i) w.val ((resolve R T i r' n w).run f) := by
  rw [resolve, dite_eq_left h] at hg ⊢
  exact recover_projected R T i w.val μ hi hf _ (hg _ List.mem_cons_self)

theorem priced {m : Monomial} (hn : 2 ≤ n) (ht : T.gens.length ≤ n^12)
    (hw : w.val.measure R ≤ (input r m).eval (Scales.mk d).P n) :
    Query.Within (fun u => u.val.measure T) f (resolve R T i r' n w)
      ⟨(fee r m).eval (Scales.mk d).P n, 1, (bits r m).eval (Scales.mk d).P n⟩ := by
  unfold resolve
  split
  · refine ⟨?_, le_refl _, ?_⟩
    · rw [Query.localCost, Query.localCost, Query.localCost, Nat.add_zero]
      exact charge_bound R T i w.val (Scales.mk d).P_pos hn ht hw
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact bit_bound R T i w.val (Scales.mk d).P_pos hn ht hw
  exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩

end GI.Vector.Homogeneous.Terminal.Lift
