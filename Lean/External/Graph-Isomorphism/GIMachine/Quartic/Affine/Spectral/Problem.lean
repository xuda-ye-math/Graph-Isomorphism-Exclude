module

public import GIMachine.Quartic.Affine.Spectral.Equality
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Split
public import GIMachine.Quartic.Solvable.Inspect.Projections

@[expose] public section

/-!
# Relating the ambient matrix words to the exact prime-field probes

Each scalar probe on the matrix algebra is followed by all prime
digits before the next entry. Likewise all scalar multiples of one
generator precede the multiples of the next generator.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open scoped IsMulCommutative

structure Problem where
  p : ℕ
  [prime : Fact p.Prime]
  F : Type
  [field : Field F]
  [finite : Finite F]
  [dec : DecidableEq F]
  [base : Algebra (ZMod p) F]
  k : ℕ
  b : Basis (Fin k) (ZMod p) F
  R : Type
  [size : Fintype R]
  [eq : DecidableEq R]
  rs : List R
  ord : Listing rs
  I : Type
  xs : List I
  M : I → Matrix R R F
  span : rowSpan F (xs.map (Spectrum.item M)) = ⊤
  comm : (Set.range M).Pairwise Commute
  reduced : IsReduced (Spectrum.algebra M)

namespace Problem

attribute [instance] prime field finite dec base size eq

variable (x : Problem)

abbrev A := Spectrum.algebra x.M

instance commute : IsMulCommutative x.A := Algebra.isMulCommutative_adjoin x.F x.comm

instance reducedRing : IsReduced x.A := x.reduced

abbrev scalar := Coordinates.fromBasis x.b
abbrev c := Transport.expanded x.scalar (Spectrum.probes x.M x.xs x.rs x.ord x.span)
abbrev raw := GI.FiniteAlgebra.Solvable.projections x.c

abbrev split := Spectrum.split x.M x.xs x.rs x.ord x.span x.scalar x.comm

theorem split_run : x.split.run RowProgram.service = x.raw.map Subtype.val := by
  dsimp only [split,Spectrum.split]
  rw [Query.run_bind,(RowProgram.projectors_spec x.c).1,Query.run]

private theorem pair_map {X Y Z : Type} (l : List X) (r : List Y) (f : X × Y → Z) :
    (l ×ˢ r).map f = l.flatMap fun x => r.map fun y => f (x,y) := by
  change (l.flatMap fun x => r.map fun y => (x,y)).map f = _
  simp only [List.map_flatMap,List.map_map,Function.comp_def]

theorem row_eq (v : x.A) : row x.c.tests v = encode x.b x.rs v.val := by
  simp only [row,values,c,scalar,Transport.expanded,Spectrum.probes,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,encode,Coeff.vector,probes,pair_map (x.rs ×ˢ x.rs)]
  rfl

abbrev labels := x.xs ×ˢ x.scalar.gens
abbrev scale (z : x.I × x.F) := z.2 • Spectrum.item x.M z.1

theorem gens_eq : x.c.gens = x.labels.map x.scale := by
  simp only [c,Transport.expanded,Transport.expandRows,Spectrum.probes,labels,scale,
    pair_map,List.flatMap_map]

end Problem
end GI.RAM.Quartic.Spectral

