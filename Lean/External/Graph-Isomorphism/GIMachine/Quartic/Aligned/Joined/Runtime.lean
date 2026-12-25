module

public import GIMachine.Quartic.Aligned.Joined.Widths

@[expose] public section

/-!
# Two fixed programs at the packet boundary

No choice of a permutation group, dimension, or row partition enters
the programs. The formulas bound all preparations by the fifth power of
a common length scale before substituting the compiler's polynomials.
-/

namespace GI.RAM.QuarticJoined.Layout

open GI.Faithful GI.Faithful.Linked

structure Programs where
  initial : Normalizer
  prepare : Preparation

theorem programs_exist : Nonempty Programs := by
  obtain ⟨i⟩ := normalizer_exists
  obtain ⟨p⟩ := preparation_exists
  exact ⟨i,p⟩

variable (D : Layout) (tail : Bits) (ops : Programs) (K : ℕ)

def startFee := ops.initial.factor*(36*D.unitCost tail)^ops.initial.power

def prepareFee := ops.prepare.factor*(250*D.unitCost tail)^ops.prepare.power

def fee := max (D.startFee tail ops) (D.prepareFee tail ops)

theorem start_run (u : Perm D.n) (z : D.Coset)
    (h : z.solutions ⊆ D.A.equality D.B u) (hz : z.generators.length ≤ D.size^2)
    (v : State) (hv : First.high K v) :
    RunsTo (ops.initial.code K) (v.set 0 (D.state tail z))
      (v.set 0 (packet (D.header tail) D.A D.B u (D.A.packet D.B u z h))) (D.fee tail ops) := by
  rw [← D.normalized_eq tail z u h]
  have hu : (D.state tail z).length + 1 ≤ 36*D.unitCost tail := by
    have := D.positive tail
    have := D.state_bound tail z hz
    omega
  apply (ops.initial.run K D tail z v hv).mono
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)).trans (le_max_left _ _)

theorem prepare_run (z : D.Coset) (a b : D.Reply)
    (hz : z.generators.length ≤ D.size^2) (ha : Tables.Compact D.size a) (hb : Tables.Compact D.size b)
    (v : State) (hv : First.high K v) :
    RunsTo (ops.prepare.code K) (v.set 0 (D.after tail z a b))
      (v.set 0 (D.select tail z a b)) (D.fee tail ops) := by
  apply (ops.prepare.run K D tail z a b v hv).mono
  have hu := D.after_bound tail z a b hz ha hb
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)).trans (le_max_right _ _)

def ofSides {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side) : Layout where
  d := d
  m := m
  s := s
  k := k
  n := n
  G := G
  Q := Q
  x := x
  A := A
  B := B

end GI.RAM.QuarticJoined.Layout
