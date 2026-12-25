module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Build
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Membership

@[expose] public section

/-!
# From simple affine stages to vector transport

The root vector pair supplies a nonzero dimension and a cocycle
vanishing on the initial invisible subgroup. Neither the recursion
nor the final transport assumes a composition-factor bound on the
faithful permutation cover.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Descent

open GI.Faithful GI.Tables GI.Bound GI.Quartic GI.FiniteAlgebra

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {w c : Monomial}

theorem node_count (h : M.Bounds n) : nodes M.dimension ≤ n ^ 7 := by
  have hn : 2 ≤ n := (by decide : 2 ≤ 16).trans h.large
  exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul hn h.dimension).trans_eq (pow_succ' n 6).symm)

theorem work_bound (h : M.Bounds n) (w : Monomial) :
    nodes M.dimension * (rate w).eval (workScale d) n ≤ (work w).eval (workScale d) n := by
  rw [work,Monomial.product_eval]
  apply Nat.mul_le_mul_right
  simpa only [Monomial.eval,pow_zero,one_mul] using node_count h

theorem calls_bound (h : M.Bounds n) (c : Monomial) :
    M.dimension * c.eval (Scales.mk d).P n ≤ (calls c).eval (Scales.mk d).P n := by
  rw [calls,Monomial.product_eval]
  apply Nat.mul_le_mul_right
  simpa only [Monomial.eval,pow_zero,one_mul] using h.dimension

def equation (y : M.VectorPair) : Affine.Job M where
  f g := M.action.act g y.source - y.source
  cocycle g h := by
    change M.action.act (g*h) y.source - y.source =
      M.action.act h (M.action.act g y.source - y.source) +
        (M.action.act h y.source - y.source)
    erw [LinearRight.act_mul,map_sub,sub_add_sub_cancel]
  target := y.target - y.source

theorem equation_silent (i : Subframe N μ M) (y : M.VectorPair) :
    i.Silent (equation y) := by
  intro g hg
  exact sub_eq_zero.mpr ((M.action.left_eq_one g).mp (i.fixed hg) y.source)

theorem equation_good (y : M.VectorPair) (a : M.Raw) (h : (equation y).Good a) : y.Good a := by
  refine ⟨h.1.trans ?_,h.2⟩
  ext g
  change M.action.act g y.source - y.source = y.target - y.source ↔ _
  rw [sub_left_inj]
  rfl

variable [DecidableEq P]

def affine (hd : 5 ≤ d) (hn : M.Bounds n) (l : Denominator N μ)
    (A : Simple N μ n r w c) (i : Subframe N μ M) (x : Affine.Job M)
    (hp : 0 < M.dimension) (hx : i.Silent x) :
    Stage d n r (Relative.presentation N) μ x.Good
      ((work w).eval (workScale d) n) ((calls c).eval (Scales.mk d).P n) := by
  let a := build hd l A i x hn hp hx
  refine (a.map (result := x.Good) Affine.Frame.Clipped.data ?_).widen
    (work_bound hn w) (calls_bound hn c)
  exact fun z hz => ⟨hz,z.short⟩

def pair (hd : 5 ≤ d) (hn : M.Bounds n) (l : Denominator N μ)
    (A : Simple N μ n r w c) (i : Subframe N μ M) (y : M.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((work w).eval (workScale d) n) ((calls c).eval (Scales.mk d).P n) :=
  (affine hd hn l A i (equation y) y.positive (equation_silent i y)).weaken (equation_good y)

def solve (hd : 5 ≤ d) (hn : N.Bounds n) (h : μ.ker ≤ N.action.left.ker)
    (l : List N.G) (hl : listGroup l = μ.ker) (ls : l.length ≤ Fintype.card P ^ 2)
    (A : Simple N μ n r w c) (y : N.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((work w).eval (workScale d) n) ((calls c).eval (Scales.mk d).P n) :=
  pair hd hn ⟨l,hl,ls⟩ A (Subframe.root N μ h) y

end GI.Vector.Homogeneous.Terminal.Descent
