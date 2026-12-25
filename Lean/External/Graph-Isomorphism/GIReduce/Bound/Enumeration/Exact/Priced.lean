module

public import GIReduce.Bound.Enumeration.Prices
public import GIReduce.Bound.Enumeration.Projection
public import GIReduce.Bound.Quartic.Exact.Services

@[expose] public section

/-!
# Prices of the actual terminal and whole-cover queries

Both invocations run the same exact solver. Request lengths and counts
are measured at the small scale. Work includes the conversion on the first
pass and the top solver and answer restoration on the second.
-/

namespace GI.Enumeration.Exact

open GI.Bound GI.Faithful GI.Faithful.Ordinary
open GI.Quartic (First Second Request ProposedReply localSize projection_allowed
  resolve diagonal_cost)
open GI.Quartic.Exact (parameters convert firstBody perform wholeTop asSecond)

variable {d : ℕ} {c : Rules}

/-- The request budget applies to the dialogue even for arbitrary replies. -/
def Priced (A : Ordinary.Exact.Solver c d) : Prop :=
  ∀ (j : Internal d) (F : Frame j) (he : F.Exact) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F he) (limits c.prices d j.measure)

theorem of_old (hd : 5 ≤ d) {A : Ordinary.Exact.Solver c d} (h : A.Priced) :
    Priced A :=
  fun j F he f => within_old hd (h j F he f)

variable (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d) (e : ℕ) (layers : Monomial)

section

variable {x : Faithful.Input d} (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)
    (f : ∀ j : First (parameters c e layers) x, j.val.Reply)

theorem convert_priced (z : t.frame.Request c) :
    Query.Within (fun j => j.val.measure) f (convert hd e layers t hs z)
      (limits (Rules.conversion e) d z.val.measure) := by
  simp only [Query.Within, convert, Query.requests, Query.localCost, Rules.conversion,
    limits, Monomial.eval, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  refine ⟨z.val.conversionFee_bound e, le_rfl, ?_⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact z.val.internal_length

theorem firstBody_priced (ha : Priced A) :
    Query.Within (fun j => j.val.measure) f (firstBody hd A e layers t hs)
      (limits (c.expanded e) d t.promote.measure) := by
  have hn := t.promote.min_measure
  apply within_substitute hd (by omega) (ha _ t.frame (cut_exact t) _)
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

theorem whole_priced (ha : Priced A) (j : Internal d)
    (f : ∀ r : Request (parameters c e layers) j, r.val.Reply) :
    Query.Within (fun r => r.val.measure) f ((wholeTop hd A e layers).expand j)
      (limits c.prices d j.measure) :=
  Query.reindex_within (asSecond hd e layers j) f
    (ha j (whole j) (whole_exact j) (fun z => f (asSecond hd e layers j z)))

theorem whole_max_priced (ha : Priced A) (j : Internal d)
    (f : ∀ r : Request (parameters c e layers) j, r.val.Reply) :
    Query.Within (localSize j) f ((wholeTop hd A e layers).expand j)
      (limits (parameters c e layers).expanded d j.measure) := by
  obtain ⟨hw, hc, hb⟩ := whole_priced hd A e layers ha j f
  refine ⟨hw, hc, ?_⟩
  intro r hr
  have hn : 2 ≤ j.measure := le_trans (by decide) j.min_measure
  apply le_trans _ (Monomial.plus_eval _ _ (request_pos d) hn)
  have he : Monomial.eval ⟨0, 1⟩ (requestScale d) j.measure = j.measure := by
    simp [Monomial.eval]
  rw [he]
  exact max_le (Nat.le_add_left _ _) ((hb r hr).trans (Nat.le_add_right _ _))

section

variable {p : Parameters} (S : Projection d p.index) (j : Internal d)
    (r : Request p j) (f : ∀ y, ProposedReply p j y)

theorem resolve_priced (hs : S.Correct) (hp : ProjectionPriced S p.layers) :
    Query.Within (fun y => y.val.measure) f (resolve hd S j r)
      (limits p.resolution d (localSize j r)) := by
  let N := localSize j r
  have hN : r.val.measure ≤ N := le_max_right _ _
  have hn : 2 ≤ N := le_trans (by decide) (r.val.min_measure.trans hN)
  let z := S.solve N r.val.topQuestion (projection_allowed j r)
  have he := diagonal_cost hd j r f z.1
  have hz := S.correct hs (projection_allowed j r)
  have hfee := r.val.fee_le hN p.mapPower z.1 hz
  refine ⟨?_, ?_, ?_⟩
  · change z.2 + r.val.fee p.mapPower z.1 + (GI.Quartic.diagonal hd j r z.1).localCost f ≤ _
    rw [he.1, Nat.add_zero]
    apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
    apply Nat.add_le_add (projection_price S hd hp (projection_allowed j r))
    change _ ≤ workScale d ^ 0 * N ^ (8 + p.mapPower)
    rw [Nat.pow_zero, Nat.one_mul]
    exact hfee
  · change ((GI.Quartic.diagonal hd j r z.1).requests f).length ≤ requestScale d ^ 0 * N ^ 0
    rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
    exact he.2.1
  · intro y hy
    change y.val.measure ≤ requestScale d ^ 0 * N ^ 15
    rw [Nat.pow_zero, Nat.one_mul]
    exact he.2.2 _ hy

theorem reduction_priced (T : Quartic.TrivialTop p d)
    (ha : ∀ f, Query.Within (localSize j) f (T.expand j) (limits p.expanded d j.measure))
    (hs : S.Correct) (hp : ProjectionPriced S p.layers) :
    Query.Within (fun y => y.val.measure) f (T.reduction hd S j)
      (limits p.secondPrice d j.measure) := by
  apply within_substitute hd (le_trans (by decide) j.min_measure) (ha _)
  exact fun r _ => resolve_priced hd S j r f hs hp

end

theorem second_priced (ha : Priced A) (S : Projection d c.index)
    (hs : S.Correct) (hp : ProjectionPriced S layers) (j : Internal d)
    (f : ∀ y, ProposedReply (parameters c e layers) j y) :
    Query.Within (fun y => y.val.measure) f ((wholeTop hd A e layers).reduction hd S j)
      (limits (parameters c e layers).secondPrice d j.measure) :=
  reduction_priced (p := parameters c e layers) hd S j f (wholeTop hd A e layers)
    (whole_max_priced hd A e layers ha j) hs hp

end GI.Enumeration.Exact
