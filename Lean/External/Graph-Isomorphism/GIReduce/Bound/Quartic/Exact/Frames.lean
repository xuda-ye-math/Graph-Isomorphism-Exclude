module

public import GIReduce.Bound.Ordinary.Exact.Solver
public import GIReduce.Bound.Quartic.Driver.Actual

@[expose] public section

/-!
# Using one exact frame solver at both entry points

A terminal split supplies the kernel for the promoted input. A whole
cover supplies the kernel for a trivial top. The structural estimates
already obtained at the smaller request threshold imply both new
request bounds. No estimate on the old running time is needed.
-/

namespace GI.Quartic.Exact

open GI.Bound GI.Faithful GI.Faithful.Ordinary

def parameters (c : Rules) (e : ℕ) (layers : Monomial) : Parameters :=
  { c.parameters e with layers := layers }

abbrev Choose (d : ℕ) :=
  (x : Faithful.Input d) → 1 < x.degree → Terminal x cutMonomial

variable {d : ℕ} {c : Rules}

def Priced (A : Ordinary.Exact.Solver c d) : Prop :=
  ∀ (j : Internal d) (F : Frame j) (he : F.Exact) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F he) (limits c.prices d j.measure)

variable (hd : 5 ≤ d) (e : ℕ) (layers : Monomial)

abbrev asSecond (j : Internal d) (z : (whole j).Request c) :
    Request (parameters c e layers) j :=
  ⟨z.val, z.property.index (whole_top j), by
    have h := z.property.degree
    rw [whole_max] at h
    exact h.trans (Nat.mul_le_mul_left _ (c.base.monotone (original_threshold hd) le_rfl))⟩

variable {x : Faithful.Input d} (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)

abbrev asFirst (hs : 1 ≤ x.degree) (z : t.frame.Request c) :
    First (parameters c e layers) x :=
  ⟨z.val.internal,
    (first_size t z.property e).trans
      ((c.initial e).bits.monotone (original_threshold hd) le_rfl),
    (first_order t z.property hs).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (c.initialOrder.monotone (original_threshold hd) le_rfl) _))⟩

def convert (hs : 1 ≤ x.degree) (z : t.frame.Request c) :
    Query (fun j : First (parameters c e layers) x => j.val.Reply) z.val.Reply :=
  .charge (z.val.conversionFee e) <|
    .ask (asFirst hd e layers t hs z) fun b => .done (z.val.extract b)

theorem convert_priced (f : ∀ j : First (parameters c e layers) x, j.val.Reply)
    (z : t.frame.Request c) :
    Query.Within (fun j => j.val.measure) f (convert hd e layers t hs z)
      (limits (Rules.conversion e) d z.val.measure) := by
  simp only [Query.Within, convert, Query.requests, Query.localCost, Rules.conversion,
    limits, Monomial.eval, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  refine ⟨z.val.conversionFee_bound e, le_rfl, ?_⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact z.val.internal_length

end GI.Quartic.Exact
