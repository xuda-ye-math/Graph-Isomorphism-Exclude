module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Endpoints
public import GIMachine.Quartic.Affine.Operators.Rank
public import GIMachine.Quartic.Elimination.Solve

@[expose] public section

/-!
# Operator coordinates for the residual subspace test

Full endomorphisms are recorded on the given spanning rows against
the ordered separating probes. This also gives the two-sided
operations needed by the constraint system and the conjugation action.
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

abbrev Space (B : Solvable.Frame) := End (ZMod B.p) B.N.V
abbrev coords (B : Solvable.Frame) := B.N.coords.endomorphisms
abbrev op (B : Solvable.Frame) := Elimination.row (coords B).tests
abbrev ops (B : Solvable.Frame) := Elimination.rows (coords B).tests

include h

theorem width : Num Γ (fun i => (coords (F i)).tests.length) :=
  (h.span.mul h.width).congr fun i => (F i).N.coords.end_lengths.2.symm

theorem generators : Word Γ (fun i => ops (F i) (coords (F i)).gens) :=
  Operators.Full.generators (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (F i).N.coords) h.prime h.width h.basis

theorem identity : Word Γ (fun i => op (F i) 1) :=
  Operators.Full.identity (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (F i).N.coords) h.width h.basis

theorem mul (T S : ∀ i, Space (F i))
    (ht : Word Γ (fun i => op (F i) (T i))) (hs : Word Γ (fun i => op (F i) (S i))) :
    Word Γ (fun i => op (F i) (T i * S i)) :=
  Operators.Full.product (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (F i).N.coords) T S h.prime h.width h.basis ht hs

theorem sub (T S : ∀ i, Space (F i))
    (ht : Word Γ (fun i => op (F i) (T i))) (hs : Word Γ (fun i => op (F i) (S i))) :
    Word Γ (fun i => op (F i) (T i - S i)) :=
  Elimination.sub_row (p := fun i => (F i).p) (V := fun i => Space (F i))
    (ds := fun i => (coords (F i)).tests) (x := T) (y := S) h.prime ht hs

theorem normal (s : ∀ i, List (F i).N.V)
    (hs : Word Γ (fun i => (F i).rows (s i))) :
    Word Γ (fun i => op (F i) (reduceRows (s i) (F i).N.coords.tests)) := by
  let n := fun i => (F i).N.coords.gens.length
  let T := fun i => reduceRows (s i) (F i).N.coords.tests
  have hw := Elimination.reduceRows (Γ := Γ.bindFin n)
    (p := fun z => (F z.1).p) (V := fun z => (F z.1).N.V)
    (fun z => (F z.1).N.coords.tests) (fun z => s z.1)
    (fun z => (F z.1).N.coords.gens.get z.2)
    (h.prime.liftFin n) (h.width.liftFin n) (hs.liftFin n)
    (Elimination.all_rows h.width h.basis)
  exact Operators.Full.pack (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (F i).N.coords) T h.width
    (Elimination.map_rows (cs := fun i => (F i).N.coords.tests)
      (l := fun i => (F i).N.coords.gens) (fun i => T i) h.span hw)

theorem project (s : ∀ i, List (F i).N.V)
    (hs : Word Γ (fun i => (F i).rows (s i))) :
    Word Γ (fun i => op (F i) (onto (F i).N.coords (s i))) :=
  sub h (fun _ => 1) (fun i => reduceRows (s i) (F i).N.coords.tests)
    (identity h) (normal h s hs)

theorem equation (rs ls : ∀ i, List (F i).N.V)
    (hr : Word Γ (fun i => (F i).rows (rs i)))
    (hl : Word Γ (fun i => (F i).rows (ls i)))
    (T : ∀ i, Space (F i)) (ht : Word Γ (fun i => op (F i) (T i))) :
    Word Γ (fun i => op (F i) (constraint (F i).N.coords (rs i) (ls i) (T i))) :=
  mul h (fun i => reduceRows (ls i) (F i).N.coords.tests)
    (fun i => T i * onto (F i).N.coords (rs i)) (normal h ls hl)
    (mul h T _ ht (project h rs hr))

end EndSpace

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
