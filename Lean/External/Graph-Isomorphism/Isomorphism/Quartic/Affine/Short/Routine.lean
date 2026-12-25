module

public import Isomorphism.Quartic.Affine.Short.Prepare
public import GIMachine.Quartic.Affine.Short.Direct
public import GIMachine.Quartic.Affine.Short.Price
public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# The complete short-intersection routine

Polynomial preprocessing reads the degree and the original two cosets.
The compressed request has a direct execution price bounded by the
common capacity. Restoring the ambient identity representation leaves
the direct answer word unchanged.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.ShortDomain

open Formula GI.Faithful GI.Vector.Affine
open GI.Quartic.Inflation (capacity)
open GI.RAM.QuarticProjection.Inflation.Walk (pow_poly)
open GI.RAM.QuarticProjection.Inflation.Linear

variable {α : Type} {b : ℕ}

theorem result (z : Descent.Intersection b) (E : Short.Engine) :
    (Short.query z.s z.t).encodeReply
      (GI.Faithful.Window.apply E.algorithm 1 (Short.query z.s z.t)).1 =
    z.output E :=
  recover z.s z.t _

theorem execute (i : ℕ) (z : α → Descent.Intersection b) (k : ℕ) :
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
  have bound := price i Short.concrete hc (z a).s (z a).t (z a).hd (z a).hN (z a).hn
  apply h.mono
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound.trans (Nat.pow_le_pow_left hn _)) _)

theorem concrete (i b : ℕ) : Descent.Intersections i b Short.concrete := by
  intro α z k
  exact (Flow.word (build z (Restrict.input _))).seq (execute i z k)

end GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
