module

public import GIReduce.Bound.LogSquared.Affine.Cut

@[expose] public section
set_option backward.proofsInPublic true
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000

/-!
# Adaptive descent inside the original cover

The quotient is solved first. Only a positive answer determines the
subgroup for the second call. Charging one unused unit at the root of
every subtree pays for all internal nodes, including failed quotients.
-/

set_option autoImplicit false
noncomputable section
namespace GI.LogSquared.Affine
open GI.Vector.Affine
variable {p d k s a b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

structure Irreducible (d k : ℕ) where
  run {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {F : Frame.{0,0} p P d} (x : Job F) : F.Envelope k s → Chief.FromCover F s →
    0 < F.dimension → F.action.Simple → x.Reply × ℕ

def Priced (A : Irreducible d k) (a b : ℕ) : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {F : Frame.{0,0} p P d} (x : Job F) (h : F.Envelope k s) (u : Chief.FromCover F s)
    (hn : 0 < F.dimension) (hi : F.action.Simple),
    (A.run x h u hn hi).2 ≤ LogSquaredBudget a b s d

def fee (a b s d : ℕ) := LogSquaredBudget 40 80 s d + LogSquaredBudget a b s d

structure Result (x : Job N) (B : ℕ) where
  reply : x.Reply
  charge : ℕ
  paid : charge + B ≤ 2 * N.dimension * B

theorem stop_cost {n m c t B : ℕ} (h : m < n) (hc : c ≤ B)
    (ht : t + B ≤ 2 * m * B) : c + t + B ≤ 2 * n * B := by
  have hl := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 h)
  rw [Nat.mul_succ,Nat.add_mul,two_mul B] at hl
  omega

theorem join_cost {n m l c t z B : ℕ} (h : l + m = n) (hc : c ≤ B)
    (ht : t + B ≤ 2 * m * B) (hz : z + B ≤ 2 * l * B) :
    c + t + z + B ≤ 2 * n * B := by
  rw [← h,Nat.mul_add,Nat.add_mul]
  omega

variable (A : Irreducible d k) (ha : Priced A a b)
def walk {N : Frame.{0,0} p P d} (x : Job N) (h : N.Envelope k s)
    (u : Chief.FromCover N s) (hn : 0 < N.dimension) : Result x (fee a b s d) :=
  let B := fee a b s d
  have hc : N.cutCharge ≤ B := (cut_cost N h).trans (Nat.le_add_right _ _)
  match N.select hn with
  | .inr hi =>
    let y := A.run x h u hn hi.down
    ⟨y.1,N.cutCharge + y.2,by
      have hz : N.cutCharge + y.2 ≤ B := Nat.add_le_add (cut_cost N h) (ha x h u hn hi.down)
      rw [Nat.mul_assoc, two_mul]
      exact Nat.add_le_add (hz.trans (Nat.le_mul_of_pos_left B hn)) (Nat.le_mul_of_pos_left B hn)⟩
  | .inl C =>
    let v := Frame.Source.start N
    let t := walk (x.quotient C) (h.upper C) (inherits u (v.upper C)) C.upper_pos
    match ht : t.reply.answer with
    | none =>
      have he : (x.quotient C).solutions = ∅ := by
        rw [← t.reply.correct,ht]
        rfl
      ⟨x.noQuotient C he,N.cutCharge+t.charge,stop_cost C.upper_lt hc t.paid⟩
    | some g =>
      have hg : g.solutions = (x.quotient C).solutions := by
        rw [← t.reply.correct,ht]
        rfl
      let z := walk (x.residual C g hg) (h.lower C g.generators (t.reply.short g ht))
        (inherits u (v.lower C g.generators)) C.lower_pos
      ⟨x.restore C g hg z.reply,N.cutCharge+t.charge+z.charge,
        join_cost C.sum_eq hc t.paid z.paid⟩
termination_by N.dimension
decreasing_by
  all_goals first | exact C.upper_lt | exact C.lower_lt

end GI.LogSquared.Affine
