module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Coefficients

@[expose] public section

/-!
# The faithful opposite algebra acting on a mixed vector space
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

open GI.RAM.Quartic.Nonunit
open GI.FiniteAlgebra
open MulOpposite


section

variable (y : Prime.Job)

abbrev basis := y.N.a.map (opLinearEquiv (ZMod y.B.p))
abbrev coordinates := Coordinates.fromBasis (basis y)
abbrev rep := GI.Position.Batches.Context.coeffAction (ZMod y.B.p) y.N.C y.N.V
abbrev Faithful := Function.Injective (rep y)
abbrev scalar (u : y.N.Cᵐᵒᵖ) := Elimination.row (coordinates y).tests u
abbrev endFrame :=
  letI : FiniteDimensional (ZMod y.B.p) y.N.V := Module.Finite.of_basis y.b
  y.r.endomorphisms

def test (l s : List y.N.V) : UnitRAM.Job where
  p := y.B.p
  A := y.N.Cᵐᵒᵖ
  V := y.N.V
  m := y.N.m
  n := y.N.n
  a := basis y
  b := y.b
  ρ := rep y
  rs := l
  ts := s

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x)

include h

theorem repAt (j : ∀ i, Fin (x i).N.m) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row (endFrame (x i)).tests (rep (x i) (basis (x i) (j i)))) := by
  let _ : ∀ i, FiniteDimensional (ZMod (x i).B.p) (x i).N.V := fun i => Module.Finite.of_basis (x i).b
  let T := fun i => rep (x i) (basis (x i) (j i))
  let n := fun i => (x i).N.n
  have rows := RestoreRAM.images h (fun i => T i)
    ((h.liftFin n).coefficient (fun z => j z.1) Sigma.snd (hj.liftFin n) (Num.finIndex Γ n))
  exact Operators.Full.pack (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (fun i => (x i).r) T (RestoreRAM.width h) rows

theorem representation : Word Γ (fun i => Elimination.rows (endFrame (x i)).tests
    ((coordinates (x i)).gens.map (rep (x i)))) := by
  let l := fun i => List.finRange (x i).N.m
  let k := fun i => (l i).length
  let j := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have len : Num Γ k := h.m.congr fun _ => List.length_finRange.symm
  have hj : Num (Γ.bindFin k) (fun z => (j z).val) :=
    (Num.finIndex Γ k).congr fun z => by
      simp only [j,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have w := repAt (h.liftFin k) j hj
  apply (Elimination.map_rows (p := fun i => (x i).B.p)
    (V := fun i => End (ZMod (x i).B.p) (x i).N.V) (I := fun i => Fin (x i).N.m)
    (l := l) (cs := fun i => (endFrame (x i)).tests)
    (fun i j => rep (x i) (basis (x i) j)) len w).congr
  intro i
  rw [show (coordinates (x i)).gens = (l i).map (basis (x i)) from rfl,List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

