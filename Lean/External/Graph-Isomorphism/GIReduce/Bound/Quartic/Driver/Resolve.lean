module

public import GIReduce.Bound.Quartic.Driver.Projection
public import GIReduce.Bound.Quartic.Driver.TwoPass

@[expose] public section

/-!
# Resolving a short request by projection and a faithful diagonal test

The top projection has a local size allowance covering both input
packets. Only a successful projection produces a diagonal question.
This question is compressed in its own degree before relabelling.
-/

namespace GI.Quartic

open GI.Bound GI.Faithful

variable {d : ℕ} {p : Parameters}

def Allowed (p : Parameters) (j : Internal d) (r : Short d) : Prop :=
  r.J.logIndex ≤ (d + 2 + Nat.clog 2 j.measure) ^ p.index ∧
    r.B.degree + 1 ≤ (j.logOrder + 1) *
      p.base.eval (requestScale d) (Nat.clog 2 j.measure + 1)

abbrev Request (p : Parameters) (j : Internal d) := {r : Short d // Allowed p j r}

def localSize (j : Internal d) (r : Request p j) := max j.measure r.val.measure

theorem projection_allowed (j : Internal d) (r : Request p j) :
    SmallIndex p.index (localSize j r) r.val.topQuestion := by
  refine ⟨r.val.top_le.trans (le_max_right _ _), r.property.1.trans ?_⟩
  exact Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.clog_mono_right _ (le_max_left _ _)) _) _

theorem domain_bound (hd : 5 ≤ d) (j : Internal d) (r : Request p j) :
    r.val.squareDegree ≤ (j.logOrder + 1) *
      p.domains.domain.eval (requestScale d) (Nat.clog 2 j.measure + 1) := by
  let P := requestScale d
  let L := Nat.clog 2 j.measure + 1
  have hq : 2 * r.val.q ≤ P ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (two_le_request hd)
      (r.val.short.trans ((Nat.le_add_right _ _).trans (degree_le_request hd)))
  have he : p.domains.domain.eval P L = p.base.eval P L * P ^ 2 := by
    simp only [Parameters.domains, Monomial.eval, Nat.pow_add]
    exact Nat.mul_right_comm _ _ _
  rw [r.val.squareDegree_eq, he, ← Nat.mul_assoc, Nat.mul_comm (2 * _)]
  exact Nat.mul_le_mul r.property.2 hq

def child (hd : 5 ≤ d) (j : Internal d) (r : Request p j)
    (z : GeneratorCoset r.val.Top) : Second p j :=
  ⟨r.val.diagonalInput r.val.computed z, domain_bound hd j r⟩

theorem child_degree (hd : 5 ≤ d) (j : Internal d) (r : Request p j)
    (z : GeneratorCoset r.val.Top) :
    (child hd j r z).val.degree = 2 * r.val.q * (r.val.B.degree + 1) :=
  r.val.diagonal_degree _ _

theorem child_bits (hd : 5 ≤ d) (j : Internal d) (r : Request p j)
    (z : GeneratorCoset r.val.Top) :
    (child hd j r z).val.measure ≤ (localSize j r) ^ 15 := by
  apply le_trans (r.val.diagonal_size r.val.computed z)
  rw [show 15 = 3 * 5 from rfl, Nat.pow_mul]
  exact Nat.pow_le_pow_left
    (r.val.square_le.trans (Nat.pow_le_pow_left (le_max_right _ _) _)) _

abbrev ProposedReply (p : Parameters) (j : Internal d) (y : Second p j) := y.val.Reply

variable (hd : 5 ≤ d) (S : Projection d p.index) (j : Internal d) (r : Request p j)

def diagonal (a : r.val.topQuestion.Reply) : Query (ProposedReply p j) r.val.Reply :=
  match a with
  | none => .done none
  | some z => .ask (child hd j r z) fun b => .done (r.val.restore r.val.computed z b)

def resolve : Query (ProposedReply p j) r.val.Reply :=
  let z := S.solve (localSize j r) r.val.topQuestion (projection_allowed j r)
  .charge (z.2 + r.val.fee p.mapPower z.1) (diagonal hd j r z.1)

variable (f : ∀ y, ProposedReply p j y)

theorem diagonal_correct (a : r.val.topQuestion.Reply) (ha : r.val.topQuestion.Good a)
    (hf : ∀ y ∈ (diagonal hd j r a).requests f, y.val.Good (f y)) :
    r.val.Good ((diagonal hd j r a).run f) := by
  cases a with
  | none => exact r.val.reject_good ha
  | some z => exact r.val.restore_good z ha _ (hf (child hd j r z) List.mem_cons_self)

theorem resolve_correct (hs : S.Correct)
    (hf : ∀ y ∈ (resolve hd S j r).requests f, y.val.Good (f y)) :
    r.val.Good ((resolve hd S j r).run f) :=
  diagonal_correct hd j r f _ (S.correct hs (projection_allowed j r)) hf

theorem diagonal_cost (a : r.val.topQuestion.Reply) :
    (diagonal hd j r a).localCost f = 0 ∧
    ((diagonal hd j r a).requests f).length ≤ 1 ∧
    ∀ y ∈ (diagonal hd j r a).requests f, y.val.measure ≤ (localSize j r) ^ 15 := by
  cases a with
  | none => exact ⟨rfl, Nat.zero_le _, fun _ h => by cases h⟩
  | some z =>
    refine ⟨rfl, le_refl _, ?_⟩
    intro y hy
    have he : y = child hd j r z := List.mem_singleton.mp hy
    rw [he]
    exact child_bits _ _ _ _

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
  · change z.2 + r.val.fee p.mapPower z.1 + (diagonal hd j r z.1).localCost f ≤ _
    rw [he.1, Nat.add_zero]
    apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
    apply Nat.add_le_add (projection_price S hd hp (projection_allowed j r))
    change _ ≤ workScale d ^ 0 * N ^ (8 + p.mapPower)
    rw [Nat.pow_zero, Nat.one_mul]
    exact hfee
  · change ((diagonal hd j r z.1).requests f).length ≤ requestScale d ^ 0 * N ^ 0
    rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
    exact he.2.1
  · intro y hy
    change y.val.measure ≤ requestScale d ^ 0 * N ^ 15
    rw [Nat.pow_zero, Nat.one_mul]
    exact he.2.2 _ hy

end GI.Quartic
