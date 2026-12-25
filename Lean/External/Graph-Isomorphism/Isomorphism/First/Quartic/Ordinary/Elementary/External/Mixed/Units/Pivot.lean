module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Ring

@[expose] public section

/-!
# Reading the first nonzero cut and its partial inverse

The cut search takes the first hit in the prescribed generator order.
The inverse is the linear solver's selected solution, defaulting to
zero on failure. These formulas do not assume a positive dimension.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.Cut (rem inversePiece firstCut loop finish decideConjugacy)

namespace Ready

variable {α : Type} {Γ : Formula.Context α} {s : α → Stage}
    (h : Ready Γ s)
include h

theorem pivot (e f : ∀ i, (s i).B)
    (he : Word Γ (fun i => (s i).row (e i))) (hf : Word Γ (fun i => (s i).row (f i))) :
    Word Γ (fun i => (s i).answer (firstCut (s i).c (e i) (f i))) := by
  let xs := fun i => (s i).c.gens.map (fun w => f i * w * e i)
  let n := fun i => (xs i).length
  have hw := h.sandwich f e hf he
  have test := Nonunit.is_zero (Γ := Γ.bindFin n)
    (p := fun z => (s z.1).p) (V := fun z => (s z.1).B)
    (fun z => (s z.1).c) (fun z => (xs z.1).get z.2)
    (Elimination.all_rows h.width hw)
  apply Nonunit.findRow xs (fun _ v => decide (v ≠ 0)) h.width hw
  apply (bit_not test).congr
  intro z
  simp only [decide_eq_true_eq]

theorem inner (x : ∀ i, (s i).B) (hx : Word Γ (fun i => (s i).row (x i))) :
    Word Γ (fun i => (s i).row (Cut.inner (s i).c (x i))) := by
  let c := fun i => (s i).c
  let T := fun i => LinearMap.mulLeftRight (ZMod (s i).p) (x i,x i)
  have u := Elimination.solve c c T x h.prime h.width h.width h.gens (h.sandwich x x hx hx) hx
  exact Nonunit.default_zero (fun i => (s i).c.tests) _ h.width u

theorem piece (e f x : ∀ i, (s i).B)
    (he : Word Γ (fun i => (s i).row (e i))) (hf : Word Γ (fun i => (s i).row (f i)))
    (hx : Word Γ (fun i => (s i).row (x i))) :
    Word Γ (fun i => (s i).row (inversePiece (e i) (f i) (x i) (Cut.inner (s i).c (x i)))) := by
  let t := fun i => Cut.inner (s i).c (x i)
  let z := fun i => e i * t i * f i
  have hz := h.mul (fun i => e i * t i) f (h.mul e t he (h.inner x hx)) hf
  exact h.mul (fun i => z i * x i) z (h.mul z x hz hx) hz

theorem rest (e x y : ∀ i, (s i).B)
    (he : Word Γ (fun i => (s i).row (e i)))
    (hx : Word Γ (fun i => (s i).row (x i))) (hy : Word Γ (fun i => (s i).row (y i))) :
    Word Γ (fun i => (s i).row (rem (e i) (x i) (y i))) :=
  h.sub e _ he (h.mul y x hy hx)

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
