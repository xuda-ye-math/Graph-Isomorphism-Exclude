module

public import GIReduce.Bound.Ordinary.Table.Local.Substitute
public import GIReduce.Bound.Ordinary.Matching.Limits

@[expose] public section

/-!
# Projected binary matching with a local action

The split is used only to intercept the outgoing compatible-table
questions. The projection, kernel recovery and answer compression
remain those of the original matching problem.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Tables

variable {G : Type} [Group G] [DecidableEq G] {d m s n : ℕ}
    (x : Problem d m s n G) {j : Internal d} {F : Frame j} {c : Rules} {r : Rates}
    {S : Table.Local.Split x.numbered} (T : Tables.Reduction r d)
    (h : Table.Local.Limits F c r S x.table) (f : ∀ u : F.Request c, u.val.Reply)

namespace Problem

def runLocal : Query (fun u : F.Request c => u.val.Reply) (Answer G) :=
  .charge (x.fee r.operation) <|
    (Table.Local.run T h).bind fun a => .done (x.restore a)

theorem shortLocal {z : GeneratorCoset G} (hz : (x.runLocal T h).run f = some z) :
    z.generators.length ≤ m ^ 2 := by
  simp only [runLocal, Query.run, Query.run_bind] at hz
  exact x.restore_length _ hz

theorem correctLocal (ht : T.Correct) (hp : T.Priced) (hu : x.Uniform)
    (hf : ∀ u ∈ (x.runLocal T h).requests f, u.val.Good (f u)) (g : G) :
    g ∈ (GeneratorCoset.interpret ((x.runLocal T h).run f)).solutions ↔
    g ∈ x.coset.solutions ∧ x.MatchesAt g := by
  simp only [runLocal, Query.requests, Query.requests_bind, List.append_nil] at hf
  simp only [runLocal, Query.run, Query.run_bind]
  exact x.restore_exact _ (Table.Local.correct T h f ht hp hf) hu g

theorem pricedLocal (hd : 5 ≤ d) (hp : T.Priced) :
    Query.Within (fun u => u.val.measure) f (x.runLocal T h)
      ((prices r).limits (Scales.mk d) x.width) := by
  obtain ⟨hw, hc, hb⟩ := Table.Local.priced T h f hd hp
  simp only [runLocal, Query.Within, Query.localCost, Query.localCost_bind, Nat.add_zero,
    Query.requests, Query.requests_bind, List.append_nil, Prices.limits, prices]
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans x.large))
    rw [Monomial.substitute_eval]
    simp only [Monomial.eval, pow_zero, one_mul]
    exact Nat.add_le_add (x.fee_bound _) (hw.trans (Monomial.mono_size _ _ x.table_size))
  · rw [Monomial.substitute_eval]
    simp only [Monomial.eval, pow_zero, one_mul]
    exact hc.trans (Monomial.mono_size _ _ x.table_size)
  · intro u hu
    rw [Monomial.substitute_eval]
    simp only [Monomial.eval, pow_zero, one_mul]
    exact (hb u hu).trans (Monomial.mono_size _ _ x.table_size)

end Problem

theorem costLocal {p : Monomial} (hd : 5 ≤ d) (hp : T.Priced)
    (hw : x.width ≤ p.eval (Scales.mk d).P j.measure) :
    (x.runLocal T h).localCost f ≤ (work r p).eval (Scales.mk d).F j.measure ∧
    ((x.runLocal T h).requests f).length ≤ (calls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨h₁, h₂, _⟩ := x.pricedLocal T h f hd hp
  rw [work, calls, Monomial.substitute_eval, Monomial.substitute_eval]
  exact ⟨h₁.trans (Monomial.mono_size _ _ (hw.trans (p.work_eval
    (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))),
    h₂.trans (Monomial.mono_size _ _ hw)⟩

end GI.Faithful.Ordinary.Matching
