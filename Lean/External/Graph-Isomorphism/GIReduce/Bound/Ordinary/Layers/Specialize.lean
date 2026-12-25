module

public import GIReduce.Bound.Ordinary.Layers.Residual

@[expose] public section

/-!
# The mixed reduction with concrete prices

The restriction on the top order, including its index exponent,
is the same before and after compilation.
-/

namespace GI.Faithful.Ordinary.Layers.Residual

variable {d a b : ℕ} {hd : 5 ≤ d} {c : Rules} (A : Layers.Residual c d hd)
    (e : ℕ) (ord : Simple.ExceptionalOrder.{0} d a)
    (V : Inflated.AffineSolver d c.index) (hp : V.Priced b)

def upgrade : Upgrade c (c.withLayers a b e) a b e d where
  use j := c.access a b e j ord V hp
  bits j := (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (c.layer_bits a b e j))
  degree _ := c.enlarged_base a b e _ (Nat.succ_pos _)
  calls j := c.layer_calls a b e j
  work j := c.layer_work a b e j

def lower : Ordinary.Residual (c.withLayers a b e) d hd :=
  A.compile (upgrade e ord V hp)

theorem lower_correct (ha : A.Correct) : (A.lower e ord V hp).Correct :=
  A.compile_correct (upgrade e ord V hp) ha

theorem lower_priced (ha : A.Priced) : (A.lower e ord V hp).Priced :=
  A.compile_priced (upgrade e ord V hp) ha

end GI.Faithful.Ordinary.Layers.Residual
