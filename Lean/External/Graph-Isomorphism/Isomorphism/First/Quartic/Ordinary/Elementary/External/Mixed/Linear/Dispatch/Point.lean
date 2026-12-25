module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Factor

@[expose] public section

/-!
# From two visible vectors to an affine input

For every ordered generator record its displacement on the source
point. The affine target is the difference between the two points.
This is the input used by the existing affine solver.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra

def point (F : Solvable.Frame) (s t : F.N.V) : Solvable.Job :=
  ⟨F,GI.FiniteAlgebra.Dispatch.Affine.point F.N s t⟩

theorem point_visible {α : Type} {Γ : Formula.Context α} {F : α → Solvable.Frame}
    (h : Solvable.Data Γ F) (s t : ∀ i, (F i).N.V)
    (hs : Word Γ (fun i => (F i).row (s i))) (ht : Word Γ (fun i => (F i).row (t i))) :
    Solvable.Input Γ (fun i => point (F i) (s i) (t i)) := by
  refine ⟨h,?_,Elimination.sub_row (p := fun i => (F i).p)
    (V := fun i => (F i).N.V) (ds := fun i => (F i).N.coords.tests)
    (x := t) (y := s) h.prime ht hs⟩
  let k := fun i => (F i).N.gens.length
  let g := fun z : Σ i, Fin (k i) => (F z.1).N.gens.get z.2
  let a := fun z : Σ i, Fin (k i) => (F z.1).N.action.act (g z) (s z.1)
  have hw := Solvable.evaluates.apply (h.liftFin k) g
    ((h.liftFin k).generatorAt Sigma.snd (Num.finIndex Γ k))
    (fun z => s z.1) (hs.liftFin k)
  have d := Elimination.sub_row (Γ := Γ.bindFin k)
    (p := fun z => (F z.1).p) (V := fun z => (F z.1).N.V)
    (ds := fun z => (F z.1).N.coords.tests) (x := a) (y := fun z => s z.1)
    (h.prime.liftFin k) hw (hs.liftFin k)
  exact Elimination.map_rows (cs := fun i => (F i).N.coords.tests)
    (l := fun i => (F i).N.gens) (fun i => (point (F i) (s i) (t i)).x.f)
    h.count d

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
