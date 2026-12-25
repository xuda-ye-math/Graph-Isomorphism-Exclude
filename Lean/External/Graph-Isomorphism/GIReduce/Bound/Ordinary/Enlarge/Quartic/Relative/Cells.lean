module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Tables
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Price
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Price

@[expose] public section

/-!
# Coordinate tables on a quotient of the ambient group

A label kernel that acts trivially on vectors also preserves each
coordinate cell by left multiplication. In particular each nonempty
cell contains whole fibers of the quotient.
-/

namespace GI.Vector.Homogeneous.Terminal.Principal

open GI.Faithful GI.FiniteAlgebra GI.Bound GI.Vector.Affine.Frame.Coordinate

variable {p d n ℓ k b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {L : Type} [Group L] {M : Affine.Frame.{0,0} p P d}

theorem visible (E : Engine M b) (x : M.VectorPair) (π : M.G →* L)
    (hk : π.ker ≤ M.action.left.ker)
    (hf : π.ker ≤ E.chart.labels.toPerm.ker) :
    Visible π (E.input x) where
  fixed := hf
  stable := by
    intro i j z hz
    change Fin E.chart.count at i j
    have he := (E.solve x i j).exact
    change (E.solve x i j).reply.data = some z at hz
    rw [hz] at he
    change RightSet (listGroup z.generators) z.rep = _ at he
    have hit := mem_rightSet_self (listGroup z.generators) z.rep
    rw [he] at hit
    intro g hg
    rw [← mul_mem_rightSet g z.rep,he]
    constructor
    · rw [E.chart.labels.act_mul,(E.chart.labels.ker_iff_fixed g).mp (hf hg) i]
      exact hit.1
    · rw [M.action.act_mul,(M.action.left_eq_one g).mp (hk hg) x.source]
      exact hit.2

def size : Monomial := ⟨0,4 * (12 * 14)⟩

theorem weight (hz : M.Bounds n) : M.action.weight ≤ n^6 := by
  have hm := M.dimension_le_width.trans hz.width
  rw [M.dimension_eq] at hm
  exact M.action.weight_le.trans hm

theorem grow (hz : M.Bounds n) {m : ℕ} (h : n ≤ m) : M.Bounds m :=
  ⟨hz.large.trans h,hz.characteristic,hz.degree.trans (Nat.pow_le_pow_left h _),
    hz.width.trans (Nat.pow_le_pow_left h _),hz.points.trans (Nat.pow_le_pow_left h _),
    hz.gens.trans (Nat.pow_le_pow_left h _)⟩

set_option exponentiation.threshold 1024 in
theorem measure [DecidableEq P] (T : LocalTable M ℓ k) (x : M.VectorPair) (hz : M.Bounds n) :
    (T.engine.input x).measure (Relative.presentation M) ≤ size.eval (Scales.mk d).P n := by
  have hs : M.SmallTable (n^4) (T.engine.input x) := by
    refine ⟨T.rows.trans ((Nat.pow_le_pow_left (weight hz) 4).trans_eq ?_),T.engine.short x⟩
    rw [← pow_mul,← pow_mul]
  rw [size,Monomial.eval,pow_zero,one_mul,pow_mul,pow_mul]
  exact hs.presentation_measure (grow hz (Nat.le_self_pow (by decide) _))

end GI.Vector.Homogeneous.Terminal.Principal
