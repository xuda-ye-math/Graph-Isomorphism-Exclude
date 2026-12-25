module

public import GIReduce.Bound.Window.Direct
public import GIReduce.Bound.Inflation.Reduction

@[expose] public section

/-!
# Replacing direct intersection by binary stabilizers

The same string solver is used for every parameter. Its cost only
depends on its own domain and list length. The extra degree exponent
needed by the perfect steps is fixed before any input is read.
-/

namespace GI.Faithful.Window

variable {p : Parameters} {d a b e c : ℕ}

structure Services (p : Parameters) (d a b : ℕ) where
  cut : LargeCut p d
  ordinary : LargeTop p d
  affine : Inflated.AffineSolver d p.index

def parameters (p : Parameters) (a c e : ℕ) : Parameters :=
  {p with direct := exponent (Inflated.fallback p a) c e}

namespace Services

variable (S : Services p d a b) (L : Solver)

structure Correct : Prop where
  cut : S.cut.Correct
  ordinary : S.ordinary.Correct

structure Priced : Prop where
  cut : S.cut.Priced
  ordinary : S.ordinary.Priced
  affine : S.affine.Priced b

def lower (c e : ℕ) : Inflated.Services (parameters p a c e) d a b where
  cut := ⟨S.cut.expand⟩
  ordinary := ⟨S.ordinary.expand⟩
  affine := S.affine
  direct := direct L e d (Inflated.fallback p a)

theorem correct (hs : S.Correct) (hl : L.Correct) : (S.lower L c e).Correct where
  cut := hs.cut
  ordinary := hs.ordinary
  direct := direct_correct L e hl

theorem priced (hd : 5 ≤ d) (hs : S.Priced) (hl : L.Priced c) : (S.lower L c e).Priced where
  cut := hs.cut
  ordinary := hs.ordinary
  affine := hs.affine
  direct := direct_priced L e hl hd

end Services
end GI.Faithful.Window
