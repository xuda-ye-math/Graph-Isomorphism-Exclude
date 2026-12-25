module

public import GIReduce.Bound.Intersection.Parameters

@[expose] public section

/-!
# Resolving each short question of the second pass

The I3 service handles the first projection. A failure ends the question.
On success the local square receives one faithful diagonal test. All
compression, lifting and projection data are computed by the parent.
-/

namespace GI.Faithful.Parameters

open GI.Bound

variable (p : Parameters) {d : ℕ} (S : Projection d p.index)

abbrev ProposedReply (j : Internal d) (y : p.Second j) := y.val.toInternal.Reply

def diagonal (j : Internal d) (r : p.Request j) (a : r.val.topQuestion.Reply) :
    Query (p.ProposedReply j) r.val.Reply :=
  match a with
  | none => .done none
  | some z => .ask (p.child j r z) fun b => .done (r.val.restore r.val.computed z b)

def resolve (j : Internal d) (r : p.Request j) : Query (p.ProposedReply j) r.val.Reply :=
  let z := S.solve (p.size j r) r.val.topQuestion (p.projection_allowed j r)
  .charge (z.2 + r.val.fee p.mapPower z.1) (p.diagonal j r z.1)

variable (j : Internal d) (r : p.Request j) (f : ∀ y, p.ProposedReply j y)

theorem diagonal_correct (a : r.val.topQuestion.Reply) (ha : r.val.topQuestion.Good a)
    (hf : ∀ y ∈ (p.diagonal j r a).requests f, y.val.Good (f y)) :
    r.val.Good ((p.diagonal j r a).run f) := by
  cases a with
  | none => exact r.val.reject_good ha
  | some z =>
    exact r.val.restore_good z ha _ (hf (p.child j r z) List.mem_cons_self)

theorem resolve_correct (hs : S.Correct)
    (hf : ∀ y ∈ (p.resolve S j r).requests f, y.val.Good (f y)) :
    r.val.Good ((p.resolve S j r).run f) :=
  p.diagonal_correct j r f _ (S.correct hs (p.projection_allowed j r)) hf

theorem diagonal_cost (a : r.val.topQuestion.Reply) :
    (p.diagonal j r a).localCost f = 0 ∧
    ((p.diagonal j r a).requests f).length ≤ 1 ∧
    ∀ y ∈ (p.diagonal j r a).requests f, y.val.measure ≤ (p.size j r) ^ 15 := by
  cases a with
  | none => exact ⟨rfl, Nat.zero_le _, fun _ h => by cases h⟩
  | some z =>
    refine ⟨rfl, le_refl _, ?_⟩
    intro y hy
    have he : y = p.child j r z := List.mem_singleton.mp hy
    rw [he]
    exact p.child_bits _ _ _

theorem resolve_priced (hd : 5 ≤ d) (hs : S.Correct) (hp : S.Priced p.layers) :
    Query.Within (fun y => y.val.measure) f (p.resolve S j r)
      (p.resolution.limits (Scales.mk d) (p.size j r)) := by
  let N := p.size j r
  let sc := Scales.mk d
  have hN : r.val.measure ≤ N := le_max_right _ _
  have hn : 2 ≤ N := le_trans (by decide) (le_trans r.val.min_measure hN)
  let z := S.solve N r.val.topQuestion (p.projection_allowed j r)
  have he := p.diagonal_cost j r f z.1
  have hz := S.correct hs (p.projection_allowed j r)
  have hfee := r.val.fee_le hN p.mapPower z.1 hz
  refine ⟨?_, ?_, ?_⟩
  · change z.2 + r.val.fee p.mapPower z.1 + (p.diagonal j r z.1).localCost f ≤ _
    rw [he.1, Nat.add_zero]
    apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
    apply Nat.add_le_add (S.priced hd hp (p.projection_allowed j r))
    change _ ≤ sc.F ^ 0 * N ^ (8 + p.mapPower)
    rw [Nat.pow_zero, Nat.one_mul]
    exact hfee
  · change ((p.diagonal j r z.1).requests f).length ≤ sc.P ^ 0 * N ^ 0
    rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
    exact he.2.1
  · intro y hy
    change y.val.measure ≤ sc.P ^ 0 * N ^ 15
    rw [Nat.pow_zero, Nat.one_mul]
    exact he.2.2 _ hy

end GI.Faithful.Parameters
