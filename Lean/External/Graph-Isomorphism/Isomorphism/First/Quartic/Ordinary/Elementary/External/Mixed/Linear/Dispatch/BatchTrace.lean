module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.BatchRule

@[expose] public section

/-!
# A complete trace of a batch scan

Every occurrence in the ordered transversal contributes the
child budget and two transitions. The final merge contributes
one transition, including for an empty transversal.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation

variable {R : Rule → Prop} {room time : ℕ}
    (X : Job) (s ws : List X.N.G) (header : Bits)
    (z : X.N.G → Option (GeneratorCoset (listGroup s)))
    (accept : ∀ i, R (prepend 7 (rule X s ws header z i)))
    (size : ∀ i, i ≤ ws.length → (scan X s ws header z i).length ≤ room)
    (small : (gather X.toFrame s ws z).length ≤ room)
    (child : ∀ w, Trace R room time (header ++ (X.restrict s w).packet)
      (reply (X.toFrame.restrict s).act (z w)))

include accept size small child

theorem trace_from (n i : ℕ) (h : i+n = ws.length) :
    Trace R room (n*(time+2)+1) (scan X s ws header z i) (gather X.toFrame s ws z) := by
  induction n generalizing i with
  | zero =>
    have e : (rule X s ws header z i).call = none := by
      dsimp only [rule]
      rw [dite_eq_right (show ¬i < ws.length by omega)]
    exact .leaf (accept i) (size i (by omega)) small e (by omega)
  | succ n ih =>
    have hi : i < ws.length := by omega
    let w := ws.get ⟨i,hi⟩
    let l : Link := ⟨header ++ (X.restrict s w).packet,reply (X.toFrame.restrict s).act (z w),
      scan X s ws header z (i+1)⟩
    have e : (rule X s ws header z i).call = some l := by
      dsimp only [rule]
      rw [dite_eq_left hi]
    exact .branch (accept i) (size i hi.le) small e (child w)
      (ih (i+1) (by omega)) (by rw [Nat.succ_mul]; omega)

theorem trace :
    Trace R room (ws.length*(time+2)+1) (scan X s ws header z 0)
      (gather X.toFrame s ws z) :=
  trace_from X s ws header z accept size small child ws.length 0 (Nat.zero_add _)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Batch


