module

public import GIReduce.Bound.LogSquared.Listed.Finish
public import GIReduce.Bound.LogSquared.Cyclic.Price
public import GITheory.Bound.LogSquared.Domain
public import GIReduce.Bound.Layers.Barrier

@[expose] public section

/-!
# The domain cut and the remaining projection problem

Choose the cutoff at the size of the enlarged packet. In particular
the large layer promise is measured against exactly the size passed
to the continuation. The upper subgroup is supplied by generators.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

open GI.LogSquaredBudget (domain coefficient sum product power)
variable {k j N M a b : ℕ}

def limit (d M k : ℕ) := domain d M ^ (k+1)

theorem degree_limit (d M k : ℕ) : d ≤ limit d M k := by
  refine le_trans ?_ (Nat.le_self_pow (Nat.succ_ne_zero k) (domain d M))
  exact (Nat.le_add_right d 2).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem fee_limit {s : ℕ} (h : s ≤ limit d M k) (c : ℕ) :
    scale s^c ≤ LogSquaredBudget (coefficient (k+1) c) (128 * coefficient (k+1) c) M d := by
  rw [scale,Scales.P,Scales.r,← pow_mul,Nat.mul_comm]
  exact LogSquaredBudget.direct_search h c

abbrev LayerAt (t : TopQuestion d) (m : ℕ) := Barrier t.J m

def transfer (B : Slice t.J) (h : t.J.cover.denominator ≤ B.group)
    (u : B.Found (.full t.J)) (hw : cap < B.width u.upper) :
    LayerAt (t.segment B h) cap where
  upper := ⟨u.upper.group,u.upper.normal,u.upper.gens,u.upper.generated,u.upper.length⟩
  strict := u.strict
  kind := u.classified
  large := by
    rw [B.width_eq _ u.strict.le] at hw
    exact hw

structure Residual (d j k : ℕ) where
  run (M : ℕ) (t : TopQuestion d) : SmallIndex j M t → t.J.cyclicLifts = [] →
    LayerAt t (limit d M k) → t.Reply × ℕ

namespace Residual
variable (A : Residual d j k)

def Correct := ∀ m (x : TopQuestion d) h he u, x.Good (A.run m x h he u).1

def Priced (a b : ℕ) := ∀ m x h he u, (A.run m x h he u).2 ≤ LogSquaredBudget a b m d

end Residual
end GI.LogSquared.Listed

