module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Loop
public import GIMachine.Quartic.Elimination.Reduce

@[expose] public section

/-!
# Visible multiplication modulo the radical

The quotient keeps all the tests on the ambient ring. A row in this
format is exactly the row of its canonical representative. After each
ambient product one reduction along the radical rows suffices.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

structure Reduction (s : Stage) where
  xs : List s.B
  span : rowSpan (ZMod s.p) xs = (Ring.jacobson s.B).restrictScalars (ZMod s.p)

namespace Reduction

variable {s : Stage} (r : Reduction s)

def quotient : Stage :=
  let _ := (s.c.representatives_injective r.xs r.span).decidableEq
  { p := s.p
    B := s.B ⧸ Ring.jacobson s.B
    c := s.c.quotient r.xs r.span }

abbrev project : s.B →+* r.quotient.B := Ideal.Quotient.mk _
abbrev repr : r.quotient.B → s.B := s.c.representatives r.xs r.span

theorem row_repr (z : r.quotient.B) : r.quotient.row z = s.row (r.repr z) := by
  simp only [Stage.row,quotient,Coordinates.quotient,Elimination.row,
    Elimination.values]
  erw [List.map_map]
  rfl

theorem row_project (u : s.B) :
    r.quotient.row (r.project u) = s.row (reduceRows r.xs s.c.tests u) :=
  r.row_repr (r.project u)

theorem product_repr (u v : r.quotient.B) :
    r.project (r.repr u * r.repr v) = u * v := by
  rw [map_mul]
  exact congrArg₂ (· * ·) (s.c.representatives_right r.xs r.span u)
    (s.c.representatives_right r.xs r.span v)

end Reduction

namespace Ready

variable {α : Type} {Γ : Formula.Context α} {s : α → Stage}
    (h : Ready Γ s) (r : ∀ i, Reduction (s i))
    (hrs : Word Γ (fun i => (s i).rows (r i).xs))
include h hrs

theorem project (u : ∀ i, (s i).B) (hu : Word Γ (fun i => (s i).row (u i))) :
    Word Γ (fun i => (r i).quotient.row ((r i).project (u i))) := by
  have a := Elimination.reduceRows (fun i => (s i).c.tests) (fun i => (r i).xs) u
    h.prime h.width hrs hu
  exact a.congr (fun i => ((r i).row_project (u i)).symm)

theorem quotient : Ready Γ (fun i => (r i).quotient) := by
  refine ⟨h.prime,h.width.congr (fun i =>
    ((s i).c.quotient_lengths (r i).xs (r i).span).2.symm),?_,?_⟩
  · let k := fun i => (s i).c.gens.length
    have a := (h.liftFin k).project (fun z => r z.1) (hrs.liftFin k)
      (fun z => (s z.1).c.gens.get z.2) (Elimination.all_rows h.width h.gens)
    exact Elimination.map_rows (l := fun i => (s i).c.gens)
      (cs := fun i => (r i).quotient.c.tests) (fun i z => (r i).project z) h.count a
  · intro β Δ e inc u v hu hv
    let a := h.weaken inc
    have x := hu.congr (fun j => (r (e j)).row_repr (u j))
    have y := hv.congr (fun j => (r (e j)).row_repr (v j))
    have w := a.mul (fun j => (r (e j)).repr (u j)) (fun j => (r (e j)).repr (v j)) x y
    apply (a.project (fun j => r (e j)) (hrs.weaken inc) _ w).congr
    intro j
    rw [Reduction.product_repr]

end Ready


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
