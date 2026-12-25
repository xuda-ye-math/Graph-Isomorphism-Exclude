module

public import GIReduce.Table.Fixed.Joint.Question

@[expose] public section

/-!
# Forwarding a joint-image dialogue

Each local request produces one request at the original base. Both
generator lists and a capped reply are converted at each occurrence.
The outgoing length and the conversion fee are polynomial in the
incoming length, including the original generators.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful GI.Bound

variable {G α : Type} [Group G] {s d : ℕ}
    (R : Numbered d s G) (Z : LocalBase d)
    (r : Rates) (t : Tables.Input G) (u : Tables.Input (G × Z.group))

def internal (r : Rates) := {r with auxiliary := ⟨0,0⟩}

def Fits := Z.degree ≤ r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R) + 1)

variable (h : Fits R Z r t)

abbrev Request := (internal r).Request (addAuxiliary R Z) u

theorem trivial_degree (q : Request R Z r u) : q.val.extra.degree ≤ 1 := by
  have he := q.property
  simpa only [Question.Allowed,internal,Monomial.eval,Nat.pow_zero,Nat.one_mul] using he

def forward (q : Request R Z r u) : r.Request R t := ⟨question Z q.val,h⟩

def fee (b : ℕ) := b ^ 14 * t.measure R ^ r.operation

def ask (q : Request R Z r u) : Cmd R r t q.val.Reply :=
  .charge (fee R r t (q.val.measure (addAuxiliary R Z)))
    (.ask (forward R Z r t u h q) fun a => .done (restore Z q.val s a))

variable (p : Cmd (addAuxiliary R Z) (internal r) u α) (f : Replies R r t)

def relay := p.substitute (ask R Z r t u h)

def induced : Replies (addAuxiliary R Z) (internal r) u := Query.induced (ask R Z r t u h) f

theorem relay_run : (relay R Z r t u h p).run f = p.run (induced R Z r t u h f) :=
  Query.run_substitute _ _ _

theorem relay_requests : (relay R Z r t u h p).requests f =
    (p.requests (induced R Z r t u h f)).map (forward R Z r t u h) := by
  rw [relay,Query.requests_substitute]
  unfold induced
  generalize p.requests (Query.induced (ask R Z r t u h) f) = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons]
    change _ :: _ = _ :: _
    exact congrArg (_ :: ·) ih

theorem relay_valid (hv : Valid f (relay R Z r t u h p)) :
    Valid (induced R Z r t u h f) p := by
  rw [Valid,relay_requests] at hv
  intro q hq
  exact restore_good Z q.val (trivial_degree R Z r u q) (f (forward R Z r t u h q))
    (hv _ (List.mem_map_of_mem hq))

def limits (b : Query.Limits) : Query.Limits :=
  ⟨b.work + b.calls * fee R r t b.bits,b.calls,b.bits ^ 13⟩

theorem relay_within {b : Query.Limits}
    (hb : Query.Within (fun q => q.val.measure (addAuxiliary R Z)) (induced R Z r t u h f) p b) :
    Query.Within (fun q => q.val.measure R) f (relay R Z r t u h p) (limits R r t b) := by
  have he : limits R r t b = b.thenRun ⟨fee R r t b.bits,1,b.bits ^ 13⟩ := by
    rw [limits,Query.Limits.thenRun,Nat.mul_one]
  rw [he,relay]
  apply Query.Within.substitute hb
  intro q hq
  refine ⟨?_,le_rfl,?_⟩
  · change fee R r t _ + 0 ≤ fee R r t b.bits
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 14)
  · intro v hv
    change v ∈ [forward R Z r t u h q] at hv
    obtain rfl := List.mem_singleton.mp hv
    exact (size Z q.val R).trans (Nat.pow_le_pow_left hq 13)

end GI.Tables.Fixed.Joint
