module

public import GIReduce.Bound.Ordinary.Matching.Price
public import GIReduce.Bound.Ordinary.Table.Substitute

@[expose] public section

/-!
# An adaptive projection test over one affordable top

Local work uses the input width and actual encoded packet. The
question count includes every occurrence in the table reduction.
-/

namespace GI.Faithful.Ordinary.Matching.Problem

open GI.Bound GI.Tables

variable {G : Type} [Group G] [DecidableEq G] {d m s n : ℕ}
    (x : Problem d m s n G) {j : Internal d} {F : Frame j} {c : Rules} {r : Rates}
    (T : Tables.Reduction r d) (h : Table.Limits F c r x.numbered x.table)
    (f : ∀ u : F.Request c, u.val.Reply)

def run : Query (fun u : F.Request c => u.val.Reply) (Answer G) :=
  .charge (x.fee r.operation) <|
    (Table.run T h).bind fun a => .done (x.restore a)

theorem short {z : GeneratorCoset G} (hz : (x.run T h).run f = some z) :
    z.generators.length ≤ m^2 := by
  simp only [run,Query.run,Query.run_bind] at hz
  exact x.restore_length _ hz

theorem correct (ht : T.Correct) (hp : T.Priced) (hu : x.Uniform)
    (hf : ∀ u ∈ (x.run T h).requests f, u.val.Good (f u)) (g : G) :
    g ∈ (GeneratorCoset.interpret ((x.run T h).run f)).solutions ↔
    g ∈ x.coset.solutions ∧ x.MatchesAt g := by
  simp only [run,Query.requests,Query.requests_bind,List.append_nil] at hf
  simp only [run,Query.run,Query.run_bind]
  exact x.restore_exact _ (Table.correct T h f ht hp hf) hu g

theorem preserves (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (x.run T h).requests f, u.val.Good (f u)) (g : G)
    (hg : g ∈ x.coset.solutions) (hm : x.MatchesAt g) :
    g ∈ (GeneratorCoset.interpret ((x.run T h).run f)).solutions := by
  simp only [run,Query.requests,Query.requests_bind,List.append_nil] at hf
  simp only [run,Query.run,Query.run_bind,x.restore_eq]
  exact x.contains _ (Table.correct T h f ht hp hf) g hg hm

def prices (r : Rates) : Prices :=
  let p := Table.price r
  ⟨(Monomial.mk 0 (exponent r.operation)).plus (p.work.substitute ⟨0,14⟩),
    p.calls.substitute ⟨0,14⟩,p.bits.substitute ⟨0,14⟩⟩

theorem priced (hd : 5 ≤ d) (hp : T.Priced) :
    Query.Within (fun u => u.val.measure) f (x.run T h)
      ((prices r).limits (Scales.mk d) x.width) := by
  obtain ⟨hw,hc,hb⟩ := Table.priced T h f hd hp
  simp only [run,Query.Within,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil,Prices.limits,prices]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans x.large))
    rw [Monomial.substitute_eval]
    simp only [Monomial.eval,pow_zero,one_mul]
    exact Nat.add_le_add (x.fee_bound _) (hw.trans (Monomial.mono_size _ _ x.table_size))
  · rw [Monomial.substitute_eval]
    simp only [Monomial.eval,pow_zero,one_mul]
    exact hc.trans (Monomial.mono_size _ _ x.table_size)
  · intro u hu
    rw [Monomial.substitute_eval]
    simp only [Monomial.eval,pow_zero,one_mul]
    exact (hb u hu).trans (Monomial.mono_size _ _ x.table_size)

end GI.Faithful.Ordinary.Matching.Problem
