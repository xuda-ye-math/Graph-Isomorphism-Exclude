module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Equation
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Dispatch

@[expose] public section

/-!
# Raised-top projection without an index hypothesis on the local group

The root keeps the actual top. Its index is bounded by the
accumulated top increment. Root and sample-row actions are sent
through the local component. This works for either structural layer.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

def comparisonWork (a : ℕ) (p : Monomial) (r : Tables.Rates) := Paired.work r (width a p)

def comparisonCalls (a : ℕ) (p : Monomial) (r : Tables.Rates) := Input.linkedCalls r (width a p)

variable {b : Bool}
variable (s : F.Stage b) (w : GeneratorCoset (u.cover.group × u.cover.group))
    (ord : ExceptionalOrder.{0} d a) (h : R.Raised F p e)
    (U : Budget a p e r c j) (T : Tables.Reduction r d)
    (ht : T.Correct) (hp : T.Priced) (hd : 5 ≤ d)

def focused : Comparison s w R c
    ((comparisonWork a p r).eval (Scales.mk d).F j.measure)
    ((comparisonCalls a p r).eval (Scales.mk d).P j.measure) :=
  letI := ((s.left w).pair_injective (s.right w)).decidableEq
  let H := options s w ord h U
  let z := ((s.left w).passes (s.right w))
  { body := (s.diagonal w).focusDispatch T H z 1 (s.offsetAction w)⁻¹
    valid f hf := ((s.diagonal w).focusDispatch_exact T H z 1
      (s.offsetAction w)⁻¹ f ht hp hf).trans ((s.left w).equalizer (s.right w) _)
    work f := ((s.diagonal w).focusDispatch_priced T H z 1 (s.offsetAction w)⁻¹ f hd hp).1
    calls f := ((s.diagonal w).focusDispatch_priced T H z 1 (s.offsetAction w)⁻¹ f hd hp).2 }

end Raised

end GI.Faithful.Ordinary.Frame
