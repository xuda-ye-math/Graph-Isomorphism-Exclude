module

public import GIReduce.Bound.Ordinary.Matching.Images

@[expose] public section

/-!
# A projected matching step in a perfect layer

Both guards operate on the received packet. On a valid, short
incoming pair they necessarily pass. The empty answer needs no
queries and propagates directly to the next lower layer.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables GI.Faithful.Inflated

variable {d a : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {c q : Rules}
    {B U : Slice (j.single hd).J} {w : PerfectStep B U} {ord : ExceptionalOrder.{0} d a}
    {r : Rates} (T : Tables.Reduction r d)
    (P : Projection F c w ord) (x : GeneratorCoset (Pair (j.single hd)))

def Clears : Prop :=
  x.generators.length ≤ (j.single hd).measure^108 ∧ Affordable F hd c (P.problem x).order

instance : Decidable (Clears P x) := by
  unfold Clears
  infer_instance

structure Access (c q : Rules) (r : Rates) (a : ℕ) (j : Internal d) : Prop where
  support : Support q r (extent a) j
  ambient : c.ambient = q.ambient
  index : c.index = q.index

variable (A : Access c q r a j) (z : (j.single hd).Pairs)

include A in
theorem fits (h : Clears P x) :
    Table.Limits F q r (P.problem x).numbered (P.problem x).table := by
  apply affordable_limits _ F hd q A.support (P.width x h.1)
  rw [Affordable,← A.ambient,← A.index]
  exact h.2

def play : Query (fun u : F.Request q => u.val.Reply) (j.single hd).Pairs :=
  match z.answer with
  | none => .done z
  | some y => .charge ((P.problem y).width^(16+r.operation)) <|
    if h : Clears P y then
      ((P.problem y).run T (fits P y A h)).bind fun b => .done ⟨b,z.visits⟩
    else .done ⟨none,z.visits⟩

variable (f : ∀ u : F.Request q, u.val.Reply)

theorem short : (j.single hd).ShortList ((play T P A z).run f) := by
  unfold play
  split
  · rename_i he
    intro y hy
    exact False.elim (Option.some_ne_none _ (hy.symm.trans he))
  simp only [Query.run]
  split
  · rename_i y _ h
    simp only [Query.run_bind,Query.run]
    intro b hb
    exact ((P.problem y).short T (fits P y A h) f hb).trans
      ((Nat.pow_le_pow_left (show (j.single hd).points + (j.single hd).points ≤
        4*(j.single hd).points by omega) _).trans (j.single hd).step_cap)
  intro y hy
  contradiction

theorem valid (ht : T.Correct) (hp : T.Priced) (hz : (j.single hd).Valid U z)
    (hs : (j.single hd).ShortList z)
    (hf : ∀ u ∈ (play T P A z).requests f, u.val.Good (f u)) :
    (j.single hd).Valid B ((play T P A z).run f) := by
  unfold play at hf ⊢
  split
  · rename_i he
    exact Perfect.empty_valid _ _ w.chief.strict.le hz he
  · rename_i y he
    have ha : Clears P y := ⟨hs _ he,P.allowed y z hz he⟩
    rw [he] at hf
    simp only [dite_eq_left ha,Query.requests_bind,Query.requests,List.append_nil] at hf
    simp only [dite_eq_left ha,Query.run_bind,Query.run]
    intro g
    have hh := (P.problem y).correct T (fits P y A ha) f ht hp (P.uniform y z hz he) hf g
    rw [show (P.problem y).MatchesAt g ↔ _ from matching_iff (representation w ord) g] at hh
    have hg := hz g
    rw [he] at hg
    refine hh.trans ⟨?_,?_⟩
    · rintro ⟨hy,hg'⟩
      obtain ⟨hl,hr,hu⟩ := hg.mp hy
      exact ⟨hl,hr,(representation_iff w ord hu).mp hg'⟩
    · rintro ⟨hl,hr,hb⟩
      have hu : (j.single hd).quotient U g.1 = (j.single hd).quotient U g.2 :=
        congrArg (Wreath.map _ (B.passage U w.chief.strict.le)) hb
      exact ⟨hg.mpr ⟨hl,hr,hu⟩,(representation_iff w ord hu).mpr hb⟩

end GI.Faithful.Ordinary.Matching
