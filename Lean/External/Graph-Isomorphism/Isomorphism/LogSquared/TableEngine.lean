module

public import Isomorphism.LogSquared.TableLink

@[expose] public section

/-!
# Matching through compact intersections on the original cover

The cap on the degree of a child is polynomial in the cover degree and
the visible class parameter. The larger bound for the number of calls
can be used for a standalone application. A recursive caller needs a
separate estimate on the number of continuing children.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Matching
open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    (H : Hint d R μ)

variable (M : Enumeration.Match r d n R μ t) (f : Replies d)

def play : Script d (Tables.Answer G) := M.body.substitute (send H)

theorem play_correct (hf : ∀ j ∈ (play H M).requests f, j.Good (f j)) :
    t.Good s ((play H M).run f) := by
  rw [play,Query.run_substitute]
  apply M.valid
  intro w hw
  apply send_correct
  intro j hj
  apply hf
  rw [play,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨w,hw,hj⟩

structure Reached (d s : ℕ) (j : Internal d) : Prop where
  compact : j.Compact
  degree : j.degree ≤ d + d*s + d
  packet : j.measure ≤ (d+d*s+d+2)^5

theorem play_shape (j : Internal d) (hj : j ∈ (play H M).requests f) :
    Reached d s j := by
  rw [play,Query.requests_substitute] at hj
  obtain ⟨w,hw,hi⟩ := List.mem_flatMap.mp hj
  obtain ⟨a,b,c⟩ := send_shape H w f (M.plain _ w hw) j hi
  exact ⟨a,b,c⟩

def cap (r : Rates) (d s n : ℕ) : Query.Limits :=
  let x := r.limits (Scales.mk d) n
  ⟨x.work + x.calls * x.bits ^ exponent r.operation,x.calls,(d+d*s+d+2)^5⟩

def Metered (M : Enumeration.Match r d n R μ t) : Prop :=
  ∀ g, Query.Within (fun w => w.val.measure R) g M.body (r.limits (Scales.mk d) n)

theorem play_price (hp : Metered M) :
    Query.Within Internal.measure f (play H M) (cap r d s n) := by
  let g := Query.induced (send (r := r) (n := n) H) f
  obtain ⟨hw,hc,hb⟩ := hp g
  refine ⟨?_,?_,fun j hj => (play_shape H M f j hj).packet⟩
  · rw [play,Query.localCost_substitute]
    refine Nat.add_le_add hw ((Query.map_sum_le _ _ _ ?_).trans (Nat.mul_le_mul_right _ hc))
    exact fun w h => (send_work H w f).trans (Nat.pow_le_pow_left (hb w h) _)
  · rw [play,Query.requests_substitute]
    refine (Query.flatMap_length_le _ _ 1 ?_).trans ?_
    · exact fun _ _ => le_rfl
    · rw [Nat.mul_one]
      exact hc

variable (main : CFSG) (op : ℕ) (hd : 5 ≤ d) (hk : d ≤ k)
    (hv : Visible μ t) (hn : t.measure R ≤ n)

def engine : Enumeration.Match (Row.Enumeration.publicRates op) d n R μ t :=
  Row.Enumeration.provider main.factors op hd R μ t hd hk H.bounded hv hn

theorem metered : Metered (engine H main op hd hk hv hn) :=
  GI.SingleExponential.Table.provider_priced main.factors op hd R μ t hk H.bounded hv hn

end GI.LogSquared.Matching
end
