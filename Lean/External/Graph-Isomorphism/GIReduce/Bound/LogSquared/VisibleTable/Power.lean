module

public import GIReduce.Bound.LogSquared.VisibleTable.Meet

@[expose] public section

/-!
# Permuted powers over a visible base
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
variable {a b : ℕ} {τ : RightAction H (Fin m)} (ρ : RightAction H (Fin n))
    (hi : μ.ker ≤ D.embed.range) (hf : (μ.comp D.embed).ker ≤ τ.toPerm.ker)
    (hr : (μ.comp D.embed).ker ≤ ρ.toPerm.ker)
    (P : Star.Flags.Parts τ)
    {X : Type} [Group X] [Finite X] [IsSimpleGroup X] [Group.IsPerfect X]
    (main : GI.CFSG) (hc : P.Copies ρ X) (ha : ¬ Simple.NaturalAlternating X)
    (hn : 0 < n) (ht : (ρ.comap (P.part Finset.univ).subtype).Transitive)
    (hb : CFSG.Scale.outerPower+1 ≤ b)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1) (hp : 40008 ≤ a)
    (M : Cells H n)

def power : Dialogue F c w u (Answer H) :=
  Gate.send h.cap (P.cataloguePower ρ D.base (h.port.pull D.embed)
    main hc ha hf hr (relations D T) (exact_relations D T hi) hn ht hb he hp M)

theorem power_trace :
    let Q := power D h ρ hi hf hr P main hc ha hn ht hb he hp M
    (Q.requests f).length ≤ (n+2)^Star.routePower a b ∧ Compact s (Q.run f) ∧
      (Rectangle (entries M) → Row.Rows (μ.comp D.embed).ker M → Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  let Z := P.cataloguePower ρ D.base (h.port.pull D.embed)
    main hc ha hf hr (relations D T) (exact_relations D T hi) hn ht hb he hp M
  obtain ⟨budget,short⟩ := P.catalogue_trace ρ D.base (h.port.pull D.embed)
    main hc ha hf hr (relations D T) (exact_relations D T hi) hn ht hb he hp M (Gate.replies h.cap f)
  obtain ⟨bound,good⟩ := Gate.trace h.cap f Z ((d+2)^(w+1)) s ((n+2)^Star.routePower a b) budget
  refine ⟨bound,?_,?_⟩
  · rw [power,Gate.run h.cap f Z]
    exact short
  intro hm hs ok
  rw [power,Gate.run h.cap f Z]
  exact (P.catalogue_rate ρ D.base (h.port.pull D.embed)
    main hc ha hf hr (relations D T) (exact_relations D T hi) hn ht hb he hp M
    (Gate.replies h.cap f) hm hs).2.2 (good ok)



theorem power_cost : (power D h ρ hi hf hr P main hc ha hn ht hb he hp M).localCost f = 0 := by
  dsimp only [power]
  refine (Gate.cost h.cap f _).trans ?_
  unfold Star.Flags.Parts.cataloguePower Star.Flags.Parts.runPower Star.Flags.Parts.matchPower
    Star.Flags.Parts.listed
  apply Star.follow_fee _ _ _ (h.free.pull _)

end GI.LogSquared.Wide.VisibleTable
end
