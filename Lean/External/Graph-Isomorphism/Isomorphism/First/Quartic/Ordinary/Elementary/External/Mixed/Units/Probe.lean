module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Matrix
public import GIMachine.Quartic.Affine.Operators.Flat

@[expose] public section

/-!
# Evaluating the two-copy equations

Each block acts on the rows of its own column. Its values are reduced
against the rows of its destination before taking their coordinates.
The flattened product order is row first, coordinate second.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.TwoCopies

namespace Job

variable (x : Job)

abbrev side (k : Fin 2) := TwoCopies.rows x.rs x.ts k
abbrev probes (r s : Fin 2) := blockTests x.ρ x.c x.rs x.ts r s
abbrev equations := TwoCopies.tests x.ρ x.c x.rs x.ts

variable (r s : Fin 2) (M : x.mat)

def value (v : x.V) :=
  reduceRows (x.side r) x.c.tests (x.ρ (M r s) v)

theorem packed :
    Coeff.vector (x.side s ×ˢ x.c.tests) (fun t => t.2 (x.value r s M t.1)) =
      Elimination.row (x.probes r s) M := by
  rw [Elimination.row,Elimination.values,probes,blockTests,List.map_map]
  rfl

theorem table :
    x.rows ((x.side s).map (x.value r s M)) =
      Coeff.matrix (x.side s) x.c.tests (fun v c => c (x.value r s M v)) := by
  rw [rows,Elimination.rows,List.map_map]
  rfl

end Job

namespace Input

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Input Γ x)
include h

theorem space_width : Num Γ (fun i => (x i).c.tests.length) :=
  Nonunit.basis_width (fun i => (x i).b) h.width

theorem side (k : Fin 2) : Word Γ (fun i => (x i).rows ((x i).side k)) := by
  fin_cases k
  · exact h.source
  · exact h.target

theorem block (r s : Fin 2) (M : ∀ i, (x i).mat)
    (hm : Word Γ (fun i => (x i).matrix (M i))) :
    Word Γ (fun i => Elimination.row ((x i).probes r s) (M i)) := by
  let l := fun i => (x i).side s
  let n := fun i => (l i).length
  let v := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let t := fun i => M i r s
  have ht := h.entry M hm r s
  have images := (h.liftFin n).act (fun z => t z.1) v (ht.liftFin n)
    (Elimination.all_rows h.space_width (h.side s))
  have values := Elimination.reduceRows (Γ := Γ.bindFin n)
    (p := fun z => (x z.1).p) (V := fun z => (x z.1).V)
    (fun z => (x z.1).c.tests) (fun z => (x z.1).side r)
    (fun z => (x z.1).ρ (t z.1) (v z)) (h.algebra.prime.liftFin n) (h.space_width.liftFin n)
    ((h.side r).liftFin n) images
  have table := Elimination.map_rows (l := l) (cs := fun i => (x i).c.tests)
    (fun i => (x i).value r s (M i)) (Elimination.count (h.side s)) values
  exact (Operators.flatten l (fun i => (x i).c.tests)
    (fun i v c => c ((x i).value r s (M i) v)) h.space_width
    (table.congr (fun i => (x i).table r s (M i)))).congr
    (fun i => (x i).packed r s (M i))

theorem equations (M : ∀ i, (x i).mat) (hm : Word Γ (fun i => (x i).matrix (M i))) :
    Word Γ (fun i => Elimination.row (x i).equations (M i)) :=
  join _ _ M (join _ _ M (join _ _ M (h.block 0 0 M hm) (h.block 0 1 M hm))
    (h.block 1 0 M hm)) (h.block 1 1 M hm)

end Input


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
