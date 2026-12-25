module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Lists
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Aligned

@[expose] public section

/-!
# Residual tests for coefficients preserving the cyclic space
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

open Formula GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite


section

variable (y : Prime.Job)

abbrev scalarCoord := Coordinates.fromBasis y.N.a
abbrev coeff (u : y.N.C) := Elimination.row (scalarCoord y).tests u

theorem oppositeRow (u : y.N.C) : coeff y u = Span.scalar y (op u) := by
  simp only [coeff,scalarCoord,Span.scalar,Span.coordinates,Span.basis,
    Elimination.row,Elimination.values,Coordinates.fromBasis,List.map_map,
    Function.comp_def,Basis.coord_apply]
  rfl

abbrev tests (rs : List y.N.V) := preservationTests y.b rs y.N.C

abbrev residual (rs : List y.N.V) (u : y.N.C) (v : y.N.V) :=
  reduceRows rs y.r.tests (op u • v)

theorem probes (rs : List y.N.V) (u : y.N.C) :
    Coeff.vector (rs ×ˢ y.r.tests) (fun z => z.2 (residual y rs u z.1)) =
      Elimination.row (tests y rs) u := by
  rw [Elimination.row,Elimination.values,tests,preservationTests,List.map_map]
  rfl

theorem table (rs : List y.N.V) (u : y.N.C) :
    y.rows (rs.map (residual y rs u)) =
      Coeff.matrix rs y.r.tests (fun v f => f (residual y rs u v)) := by
  rw [Prime.Job.rows,Elimination.rows,List.map_map]
  rfl

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x) (l : ∀ i, List (x i).N.V)
    (hl : Word Γ (fun i => (x i).rows (l i)))

include h hl

theorem residualAt (u : ∀ i, (x i).N.C) (hu : Word Γ (fun i => coeff (x i) (u i)))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row (residual (x i) (l i) (u i) (v i))) := by
  have w := Span.scalarAt h (fun i => op (u i)) v (hu.congr fun _ => oppositeRow _ _) hv
  exact Elimination.reduceRows (fun i => (x i).r.tests) l (fun i => op (u i) • v i)
    h.prime (RestoreRAM.width h) hl w

theorem testAt (u : ∀ i, (x i).N.C) (hu : Word Γ (fun i => coeff (x i) (u i))) :
    Word Γ (fun i => Elimination.row (tests (x i) (l i)) (u i)) := by
  let n := fun i => (l i).length
  have e := Span.entries h hl
  have w := residualAt (h.liftFin n) (fun z => l z.1) (hl.liftFin n) (fun z => u z.1)
    (hu.liftFin n) (fun z => (l z.1).get z.2) e.entries
  have m := Elimination.map_rows (l := l) (cs := fun i => (x i).r.tests)
    (fun i => residual (x i) (l i) (u i)) e.count w
  have a := Operators.flatten l (fun i => (x i).r.tests)
    (fun i v f => f (residual (x i) (l i) (u i) v))
    (RestoreRAM.width h) (m.congr fun _ => table _ _ _)
  exact a.congr fun _ => probes _ _ _

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

