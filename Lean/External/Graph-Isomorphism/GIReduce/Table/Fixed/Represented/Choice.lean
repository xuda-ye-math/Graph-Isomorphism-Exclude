module

public import GIReduce.Table.Fixed.First
public import GITheory.Table.Label.Representation
public import GITheory.Group.Abelian.Order

@[expose] public section

/-!
# Choosing between chief factors and clustered actions

The choice sees only the faithful image and an abelian minimal normal
subgroup. A proof about the product of abelian factors is sufficient to
select the ordinary traversal. The second branch supplies a different
action of the image, including the data for the clustered label solver.
-/

namespace GI.Tables.Fixed.Represented

open GI.Bound

variable {d k c : ℕ}

inductive Decision (x : ImageTask d k) (c : ℕ) where
  | serial (h : abelianOrder x.P ≤ x.N ^ (k + 4))
  | represented (z : Label.Representation x.P) (h : z.Bounded x.b d c)

structure Chooser (d k c : ℕ) where
  choose (x : ImageTask d k) (F : First x) (hf : IsMulCommutative F.U) : Decision x c × ℕ

namespace Chooser

variable (C : Chooser d k c) {r : Rates}

def Priced (r : Rates) : Prop :=
  ∀ x F hf, (C.choose x F hf).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

theorem priced_widen (a : Monomial) (hc : C.Priced r) : C.Priced (supplement r a) := by
  intro x F h
  apply le_trans (hc x F h)
  have hn := le_trans (by decide : 2 ≤ 16) x.min_size
  exact (Nat.le_add_right _ _).trans
    (Monomial.plus_eval r.localPrice.work a (Scales.mk d).P_pos hn)

end Chooser

end GI.Tables.Fixed.Represented
