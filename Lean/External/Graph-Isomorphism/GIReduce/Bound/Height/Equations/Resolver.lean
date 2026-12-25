module

public import GIReduce.Bound.Height.Equations.Dispatch

@[expose] public section

/-!
# One elementary resolver for all pending requests

A single pair of monomials controls the top services on both frames.
The two bridges are derived from the shared scope. Ordinary and late
jobs pass through with their full allowance unchanged.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound

variable {d k : ℕ} {i j : Internal d} {F : Frame j} {R : Frame i}
    {c C q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {u v : Monomial}

structure EquationKit (F : Frame j) (hd : 5 ≤ d) (k : ℕ) (q : Rules) (u v : Monomial) where
  original : F.EquationTop hd k q u v
  copied : ∀ z : GeneratorCoset F.Fiber, (F.originalFrame z).EquationTop hd k q u v

namespace EquationKit

def resolver (S : F.EquationKit hd k q u v) (B : R.Bridge F C (simultaneous c q))
    (g : ∀ p : F.Open ht hd k, R.ShortProgram C p.Reply) :
    ∀ p : F.Pending ht hd k, Resolve (u.substitute copySize) (v.substitute copySize) g p
  | .ordinary t => Resolution.forward _ _ g (.ordinary t)
  | .late w => Resolution.forward _ _ g (.late w)
  | .lateCopy z w => Resolution.forward _ _ g (.lateCopy z w)
  | .affine x => Resolution.direct g S.original (B.trans (F.first_allowed c q)) x
  | .affineCopy z x =>
    Resolution.copy g z (S.copied z) (B.trans (F.second_allowed z c q)) x

def ofFamily
    (T : ∀ {w : Internal d} (H : Frame w), H.Exact → H.EquationTop hd k q u v)
    (ht : F.Exact) : F.EquationKit hd k q u v :=
  ⟨T F ht,fun z => T (F.originalFrame z) (F.original_top ht z)⟩

end EquationKit

end GI.Faithful.Ordinary.Frame
