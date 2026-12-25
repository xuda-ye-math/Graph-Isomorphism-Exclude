module

public import GIReduce.Table.Fixed.Represented.Choice

@[expose] public section

/-!
# Lists of potential clustered permutation actions

The producer can return all candidates without testing any local
orders. It has to cover the large-product case. The serial case can
have an arbitrary list, including the empty one.
-/

namespace GI.Tables.Fixed.Represented

variable {d k c : ℕ}

structure Candidate (x : ImageTask d k) where
  z : Label.Representation x.P
  degree : z.n ≤ x.b
  clusters : z.m ≤ Nat.clog 2 x.b

structure Enumeration (d k c : ℕ) where
  build (x : ImageTask d k) (F : First x) (hf : IsMulCommutative F.U) : List (Candidate x) × ℕ
  length : ∀ x F hf, (build x F hf).1.length ≤ x.b
  complete : ∀ x F hf, abelianOrder x.P ≤ x.N ^ (k + 4) ∨
    ∃ y ∈ (build x F hf).1, y.z.Bounded x.b d c

namespace Enumeration

variable (E : Enumeration d k c)

def Priced (r : Rates) : Prop :=
  ∀ x F hf, (E.build x F hf).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

def ofCandidates
    (l : ∀ (x : ImageTask d k) (F : First x), IsMulCommutative F.U → List (Candidate x))
    (work : ∀ (x : ImageTask d k) (F : First x), IsMulCommutative F.U → ℕ)
    (length : ∀ x F hf, (l x F hf).length ≤ x.b)
    (complete : ∀ x F hf, abelianOrder x.P ≤ x.N ^ (k + 4) ∨
      ∃ y ∈ l x F hf, y.z.Bounded x.b d c) : Enumeration d k c where
  build x F hf := (l x F hf, work x F hf)
  length := length
  complete := complete

end Enumeration

end GI.Tables.Fixed.Represented
