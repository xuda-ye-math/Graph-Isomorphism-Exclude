module

public import GIReduce.Bound.Solvable.Leaf
public import GIReduce.Bound.Solvable.Plan
public import GIReduce.Algebra.Finite.Cost.Assembly.Effective

@[expose] public section

/-!
# Bounds on the affine input

At a singleton the homogeneous generators are already compressed on
the double cover. The affine answer has the same quadratic bound.
A sixth power of the original packet size bounds the characteristic,
coordinate count, faithful degree and both input and output list lengths.
-/

namespace GI.Faithful.Layer.Site

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open scoped IsMulCommutative

variable {G H S : Type} [Group G] [Group H] [Group S] {q n : ℕ}
    {w : S →* Wreath G (Fin q)} {f : G →* H} {i : Fin q}
    {a : GeneratorCoset (S × S)}
    [DecidableEq S] (D : Service.Domain (S × S) (Pair n))
    (e : Site w f i a) (M : Subgroup G) [M.Normal] [Finite M] [IsMulCommutative M]
    (hs : SolvableAction M) (hk : f.ker = M) {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive M)] (c : Coordinates (ZMod p) (Additive M))

theorem answer_length (hl : 2^a.generators.length ≤ Nat.card (S × S))
    {b : GeneratorCoset (S × S)} (hb : answer D e M hs hk c = some b) :
    b.generators.length ≤ (2*n)^2 := by
  have ht : Nat.card (Pair n) * Nat.card (Pair n) = (2*n)^2 := by
    rw [Nat.card_eq_fintype_card,pair_card,two_mul,sq]
  have hv := Cost.affine_short (job D e M hs hk c)
    (by rw [gens,ht]; exact short_pair D hl)
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [List.length_map,← ht]
  exact hv z hz

end GI.Faithful.Layer.Site

namespace GI.Faithful.TopQuestion

open GI.Tables GI.Faithful.Layer

variable {d : ℕ} (t : TopQuestion d)

def affineInput := t.measure^6

theorem affineInput_min : 16 ≤ t.affineInput :=
  t.min_measure.trans (Nat.le_self_pow (by decide) _)

theorem affineInput_degree : t.J.degree ≤ t.affineInput := by
  have h := t.degree_le
  exact (by omega : t.J.degree ≤ t.measure).trans (Nat.le_self_pow (by decide) _)

theorem affineInput_square : t.J.degree^2 ≤ t.affineInput := by
  have h := t.degree_le
  exact Size.up ((by decide : 2 ≤ 16).trans t.min_measure)
    (Nat.pow_le_pow_left (by omega : t.J.degree ≤ t.measure) 2) (by decide)

theorem affineInput_pair : (2*t.points)^2 ≤ t.affineInput := by
  have h := Size.mul (Size.one ((by decide : 2 ≤ 16).trans t.min_measure)) t.points_bound
  rw [sq]
  exact Size.mul h h

theorem affineInput_card : t.points + t.points ≤ t.affineInput := by
  rw [← two_mul]
  exact (Nat.le_self_pow (by decide) _).trans t.affineInput_pair

abbrev pairDomain := fixedDomain t.faithful t.faithful_injective

end GI.Faithful.TopQuestion
