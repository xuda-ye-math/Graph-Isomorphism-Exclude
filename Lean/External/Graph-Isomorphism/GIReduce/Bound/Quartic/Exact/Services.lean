module

public import GIReduce.Bound.Quartic.Exact.Frames

@[expose] public section

/-!
# Exact terminal and whole-cover dialogues for quartic intersection

The terminal selector chooses a concrete split before the first dialogue.
Its recovery is the last operation at the parent. The second invocation
runs the same solver on the whole intermediate cover and passes its
short requests directly to the projection and diagonal resolver.
-/

namespace GI.Quartic.Exact

open GI.Bound GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} {c : Rules} (hd : 5 ≤ d) (pick : Choose d) (A : Ordinary.Exact.Solver c d)
    (e : ℕ) (layers : Monomial)

section

variable {x : Faithful.Input d} (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)

def firstBody (hs : 1 ≤ x.degree) :
    Query (fun j : First (parameters c e layers) x => j.val.Reply) t.promote.Reply :=
  (A.expand _ t.frame (cut_exact t)).substitute (convert hd e layers t hs)

def perform (hs : 1 ≤ x.degree) :
    Query (fun j : First (parameters c e layers) x => j.val.Reply) x.Reply :=
  .charge (t.conversionFee e) <|
    (firstBody hd A e layers t hs).bind fun z => .done (t.recover z)

variable (f : ∀ j : First (parameters c e layers) x, j.val.Reply)

theorem firstBody_correct (ha : A.Correct)
    (hf : ∀ j ∈ (firstBody hd A e layers t hs).requests f, j.val.Good (f j)) :
    t.promote.Good ((firstBody hd A e layers t hs).run f) := by
  rw [firstBody, Query.run_substitute]
  apply ha
  intro z hz
  rw [firstBody, Query.requests_substitute] at hf
  exact z.val.extract_good _ (hf (asFirst hd e layers t hs z)
    (List.mem_flatMap.mpr ⟨z, hz, List.mem_cons_self⟩))

theorem perform_correct (ha : A.Correct)
    (hf : ∀ j ∈ (perform hd A e layers t hs).requests f, j.val.Good (f j)) :
    x.Good ((perform hd A e layers t hs).run f) := by
  simp only [perform, Query.run, Query.run_bind]
  apply t.recover_good
  apply firstBody_correct hd A e layers t hs f ha
  simpa only [perform, Query.requests, Query.requests_bind, List.append_nil] using hf

theorem firstBody_priced (ha : Priced A) :
    Query.Within (fun j => j.val.measure) f (firstBody hd A e layers t hs)
      (limits (c.expanded e) d t.promote.measure) := by
  have hn := t.promote.min_measure
  apply within_substitute (by omega) (ha _ t.frame (cut_exact t) _)
  exact fun z _ => convert_priced hd e layers t hs f z

theorem perform_priced (ha : Priced A) :
    Query.Within (fun j => j.val.measure) f (perform hd A e layers t hs)
      (limits (c.initial e) d (x.degree + 2)) := by
  obtain ⟨hw, hc, hb⟩ := firstBody_priced hd A e layers t hs f ha
  simp only [Query.Within, perform, Query.localCost, Query.localCost_bind, Nat.add_zero,
    Query.requests, Query.requests_bind, List.append_nil]
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ (Monomial.plus_eval (Rules.initialization e)
      ((c.expanded e).work.substitute Rules.anchor) (work_pos d) (by omega : 2 ≤ x.degree + 2))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add ?_ (hw.trans ((c.expanded e).work.mono_size _ (anchor_le t _)))
    simpa only [Rules.initialization, Monomial.eval, Nat.pow_zero, Nat.one_mul]
      using t.conversionFee_bound e
  · change _ ≤ ((c.expanded e).calls.substitute Rules.anchor).eval (requestScale d) _
    rw [Monomial.substitute_eval]
    exact hc.trans ((c.expanded e).calls.mono_size _ (anchor_le t _))
  · intro j hj
    change _ ≤ ((c.expanded e).bits.substitute Rules.anchor).eval (requestScale d) _
    rw [Monomial.substitute_eval]
    exact (hb j hj).trans ((c.expanded e).bits.mono_size _ (anchor_le t _))

end

def cut : Quartic.Cut (parameters c e layers) d where
  expand x hs _ := perform hd A e layers (pick x hs) hs.le

def wholeTop : Quartic.TrivialTop (parameters c e layers) d where
  expand j := Query.reindex (asSecond hd e layers j) (A.expand j (whole j) (whole_exact j))

theorem cut_correct (ha : A.Correct) : (cut hd pick A e layers).Correct :=
  fun _ _ _ f => perform_correct hd A e layers _ _ f ha

theorem cut_priced (ha : Priced A) : (cut hd pick A e layers).Priced :=
  fun _ _ _ f => perform_priced hd A e layers _ _ f ha

theorem whole_correct (ha : A.Correct) : (wholeTop hd A e layers).Correct := by
  intro j f hf
  rw [wholeTop, Query.reindex_run]
  apply ha
  intro z hz
  apply hf (asSecond hd e layers j z)
  rw [wholeTop, Query.reindex_requests]
  exact List.mem_map.mpr ⟨z, hz, rfl⟩

theorem whole_priced (ha : Priced A) : (wholeTop hd A e layers).Priced := by
  intro j f
  exact Query.reindex_within (asSecond hd e layers j) f
    (ha j (whole j) (whole_exact j) (fun z => f (asSecond hd e layers j z)))

variable (S : Projection d c.index)

def services : Quartic.Services (parameters c e layers) d where
  cut := cut hd pick A e layers
  ordinary := wholeTop hd A e layers
  projection := S

theorem correct (ha : A.Correct) (hs : S.Correct) : (services hd pick A e layers S).Correct :=
  ⟨cut_correct hd pick A e layers ha, whole_correct hd A e layers ha, hs⟩

theorem priced (ha : Priced A) (hs : ProjectionPriced S layers) :
    (services hd pick A e layers S).Priced :=
  ⟨cut_priced hd pick A e layers ha, whole_priced hd A e layers ha, hs⟩

end GI.Quartic.Exact
