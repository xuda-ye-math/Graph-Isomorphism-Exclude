module

public import Isomorphism.Quartic.Affine.Short.Routine
public import GIMachine.SingleExponential.Affine.Short.Price
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Short.Interface

@[expose] public section

/-!
# The complete short-intersection routine
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.ShortDomain

open Formula GI.Faithful GI.Vector.Affine
open GI.SingleExponential.Inflation (capacity)
open GI.RAM.QuarticProjection.Inflation.Walk (pow_poly)
open GI.RAM.QuarticProjection.Inflation.Linear

variable {α : Type} {b : ℕ}

theorem singleExponentialExecute (i : ℕ) (z : α → Descent.Intersection b) (k : ℕ) :
    Flow k (fun a => (z a).d) (fun a => capacity (z a).d i (z a).N)
      (fun a => (Short.query (z a).s (z a).t).payload.encode)
      (fun a => (z a).output Short.concrete) := by
  obtain ⟨c,hc⟩ := Short.concrete_priced
  let e := GI.Faithful.Window.exponent b c 1
  refine ⟨GI.RAM.Window.directProgram (k+7),_,
    (Poly.const (GI.RAM.Window.directFactor (k+7))).mul (pow_poly (e*120)),?_⟩
  intro a n hn _ r _ hs
  have h := direct k (z a).s (z a).t r hs
  rw [result (z a) Short.concrete] at h
  have bound := singleExponentialPrice i Short.concrete hc (z a).s (z a).t (z a).hd (z a).hN (z a).hn
  apply h.mono
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound.trans (Nat.pow_le_pow_left hn _)) _)

theorem singleExponentialConcrete (i b : ℕ) : Descent.SingleExponentialIntersections i b Short.concrete := by
  intro α z k
  exact (Flow.word (build z (Restrict.input _))).seq (singleExponentialExecute i z k)

end GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
