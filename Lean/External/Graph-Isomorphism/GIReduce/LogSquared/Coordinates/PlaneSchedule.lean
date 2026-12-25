module

public import GIReduce.LogSquared.Coordinates.PlaneTail

@[expose] public section

/-! # Construct the orthogonal schedule by four successive first-pair scans -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.Height.OuterBudget.Quad
open GI.LogSquared.Classical.Polar GI.LogSquared.Models
open QuadraticMap Module

namespace PlaneScan
variable {F W : Type} [Field F] [DecidableEq F] [Finite F] [AddCommGroup W] [Module F W]
    [Finite W] (Q : QuadraticForm F W) (s : List W)


abbrev Build (F : Type) [Field F] [Finite F] (k : ℕ) :=
  ∀ {Z : Type} [AddCommGroup Z] [Module F Z] [Finite Z]
    (B : QuadraticForm F Z) (xs : List Z), (∀ x, x ∈ xs) →
      B.polarBilin.Nondegenerate → finrank F Z ≤ k → Schedule F B

def continueAt {Q : QuadraticForm F W} (s : List W) (hs : ∀ x, x ∈ s)
    (D : Plane Q) (hd : D.tail.polarBilin.Nondegenerate)
    {k : ℕ} (nextLayer : Build F k) (bound : finrank F D.rest ≤ k) : Schedule F D.tail :=
  nextLayer D.tail (tail s D) (full s D hs) hd bound

def step (hs : ∀ x, x ∈ s) (hq : Q.polarBilin.Nondegenerate)
    (hm : 20 ≤ finrank F W) {k : ℕ} (hk : finrank F W ≤ k+1)
    (nextLayer : Build F k) : Schedule F Q := by
  let A := first Q s hs hq (by omega)
  have ha := Levi.tail_nondeg A hq
  have ea := A.dimension
  let B := first A.tail (tail s A) (full s A hs) ha (by omega)
  have hb := Levi.tail_nondeg B ha
  have eb := B.dimension
  let u := tail (tail s A) B
  have hu : ∀ x, x ∈ u := full _ B (full s A hs)
  let C := first B.tail u hu hb (by omega)
  have hc := Levi.tail_nondeg C hb
  have ec := C.dimension
  let v := tail u C
  have hv : ∀ x, x ∈ v := full u C hu
  let D := first C.tail v hv hc (by omega)
  have hd := Levi.tail_nondeg D hc
  have ed := D.dimension
  exact .next (triple A B C) (counted_triple A B C) hq hc hm D
    (continueAt v hv D hd nextLayer (by omega))

def advance (hs : ∀ x, x ∈ s) (hq : Q.polarBilin.Nondegenerate)
    {k : ℕ} (hk : finrank F W ≤ k+1) (nextLayer : Build F k) : Schedule F Q :=
  if h : finrank F W ≤ 19 then .last h
  else step Q s hs hq (by omega) hk nextLayer

def build (F : Type) [Field F] [Finite F] [DecidableEq F] : ∀ k, Build F k
  | 0 => fun _ _ _ _ hk => .last (hk.trans (by decide))
  | k+1 => fun B xs hs hb hk => advance B xs hs hb hk (build F k)

def ordered (hs : ∀ x, x ∈ s) (hq : Q.polarBilin.Nondegenerate) : Schedule F Q :=
  build F (finrank F W) Q s hs hq le_rfl

end PlaneScan

end GI.LogSquared.Coordinates.Native
end
