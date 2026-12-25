module

public import GIReduce.Vector.Homogeneous.Enumeration.Provider
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Uniform

@[expose] public section

/-!
# Rebase short wreath requests on the original cover

An answer is pulled back along the subgroup embedding coordinate by
coordinate. All projected solutions belong to its image, since this
subgroup contains the invisible kernel. Counts and sizes hold for every
reply, even when it is inconsistent.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift.Enumeration

open GI.Faithful GI.Tables GI.Bound

variable {G H L : Type} [Group G] [Group H] [Group L] {k s d n n' : ℕ}
    {r r' : Rates} (R : Numbered k s G) (T : Numbered k s H) (i : G →* H)
    (w : Call d r n' G k)

def resolve (r' : Rates) (n : ℕ) (w : Call d r n' G k) :
    Dialogue d r' n H k w.val.Reply :=
  if h : w.val.extra.degree = 0 then
    .charge (charge R T i w.val r.operation) <|
      .ask (ambient i w h) fun z => .done (recover R T i w.val z)
  else .done none

variable (f : ∀ u : Call d r' n H k, u.val.Reply)

theorem valid (μ : H →* L) (hi : Function.Injective i) (hf : μ.ker ≤ i.range)
    (h : w.val.extra.degree = 0)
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

variable {α : Type} (q : Dialogue d r n' G k α)

def transport (r' : Rates) (n : ℕ) : Dialogue d r' n H k α :=
  q.substitute (resolve R T i r' n)

variable (hs : Terminal.Enumeration.NoExtra q) (f : ∀ u : Call d r' n H k, u.val.Reply)

include hs

theorem correct (μ : H →* L) (hi : Function.Injective i) (hf : μ.ker ≤ i.range)
    {good : α → Prop} (hv : Sound (fun w => Projected s (μ.comp i) w.val) q good) :
    Sound (fun u => Projected s μ u.val) (transport R T i q r' n) good := by
  intro g hg
  rw [transport, Query.run_substitute]
  rw [transport, Query.requests_substitute] at hg
  apply hv
  intro w hw
  apply valid R T i w g μ hi hf (hs _ w hw)
  exact fun u hu => hg u (List.mem_flatMap.mpr ⟨w, hw, hu⟩)

omit hs in
theorem transport_priced (hp : Priced R q) (hn : 2 ≤ n) (ht : T.gens.length ≤ n^12)
    (m : Monomial) (hs : n' ≤ m.eval (Scales.mk d).P n)
    (f : ∀ u : Call d r' n H k, u.val.Reply) :
    Query.Within (fun u => u.val.measure T) f (transport R T i q r' n)
      ⟨rawWork r m d n, (calls r m).eval (Scales.mk d).P n, (bits r m).eval (Scales.mk d).P n⟩ := by
  have h := Prices.within_mono (hp (Query.induced (resolve R T i r' n) f)) hs
  have hh := Query.Within.substitute h
    (inner := ⟨(fee r m).eval (Scales.mk d).P n, 1, (bits r m).eval (Scales.mk d).P n⟩)
    (fun w hw => priced R T i w f hn ht (by rw [input,Monomial.substitute_eval]; exact hw))
  simpa only [transport,Query.Limits.thenRun,Prices.limits,Rates.mixed,rawWork,
    calls,Monomial.substitute_eval,Nat.mul_one] using hh

end GI.Vector.Homogeneous.Terminal.Lift.Enumeration
