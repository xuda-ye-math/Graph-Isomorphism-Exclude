module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Equations
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# Computing the window and the canonical projection lift

Both use the same homogeneous maps. For the window we retain their
kernel rows. To construct the lift we solve the two simultaneous
equations and use the exact default convention of Dispatch.lift.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra Module
open GI.FiniteAlgebra.Dispatch (Rows constraint onto requirements lift windowRows)

namespace EndSpace

variable {α : Type} {Γ : Formula.Context α}
    {F : α → Solvable.Frame} (h : Solvable.Data Γ F)

variable (r s : ∀ i, List (F i).N.V)
    (hr : Word Γ (fun i => (F i).rows (r i)))
    (hs : Word Γ (fun i => (F i).rows (s i)))

include h hr hs

theorem window :
    Word Γ (fun i => ops (F i) (windowRows (F i).N.coords (r i) (s i))) := by
  let T := fun i => constraint (F i).N.coords (r i) (s i)
  let c := fun i => coords (F i)
  let n := fun i => (c i).gens.length
  have hw := equation (h.liftFin n) (fun z => r z.1) (fun z => s z.1)
    (hr.liftFin n) (hs.liftFin n) (fun z => (c z.1).gens.get z.2)
    (Elimination.all_rows (width h) (generators h))
  exact Equations.kernel c c T h.prime (width h) (width h) (generators h)
    (Elimination.map_rows (cs := fun i => (c i).tests) (l := fun i => (c i).gens)
      (fun i => T i) (Elimination.count (generators h)) hw)

theorem projection :
    Word Γ (fun i => op (F i) (lift (F i).N.coords (r i) (s i))) := by
  let T := fun i => requirements (F i).N.coords (r i) (s i)
  let c := fun i => coords (F i)
  let n := fun i => (c i).gens.length
  let L := fun i => r i ++ s i
  let U := fun i => constraint (F i).N.coords (L i) (r i)
  let V := fun i => constraint (F i).N.coords (L i) (s i)
  let b := fun i => ((0 : Space (F i)), V i 1)
  have hl := Elimination.append_rows hr hs
  let t := fun z : Σ i, Fin (n i) => (c z.1).gens.get z.2
  have ht := Elimination.all_rows (width h) (generators h)
  have hu := equation (h.liftFin n) (fun z => L z.1) (fun z => r z.1)
    (hl.liftFin n) (hr.liftFin n) t ht
  have hv := equation (h.liftFin n) (fun z => L z.1) (fun z => s z.1)
    (hl.liftFin n) (hs.liftFin n) t ht
  have hw := Equations.pair (Γ := Γ.bindFin n)
    (p := fun z => (F z.1).p) (V := fun z => Space (F z.1))
    (fun z => c z.1) (fun z => U z.1 (t z)) (fun z => V z.1 (t z)) hu hv
  have images := Elimination.map_rows (cs := fun i => (c i).double.tests)
    (l := fun i => (c i).gens) (fun i => T i) (Elimination.count (generators h)) hw
  have goal := Equations.pair c (fun _ => 0) (fun i => V i 1)
    (Elimination.zero_row _ (width h)) (equation h L s hl hs (fun _ => 1) (identity h))
  have answer := Elimination.solve c (fun i => (c i).double) T b h.prime
    (width h) (Equations.width c (width h)) (generators h) images goal
  exact Nonunit.default_zero (fun i => (c i).tests) _ (width h) answer

end EndSpace

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
