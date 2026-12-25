module

public import GIE.Vectors.Minimal

@[expose] public section

/-! # Reading every intertwiner and selecting the first nonzero restriction -/

noncomputable section
namespace GIE.Vectors.Query

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.LogSquared.ModuleTest GIE.Machine

variable {α : Type} {Γ : Context α} {z : α → Query}

namespace Read

variable (h : Read Γ z) (r : ∀ i, (z i).Screen) (hr : Word Γ (fun i => (r i).code))
include h hr

theorem candidates_word :
    Word Γ (fun i => Elimination.rows (z i).N.coords.endomorphisms.tests
      (candidates (z i).N (r i).rows)) := by
  have u := arrow_word (fun i => (z i).N.coords) (fun i => (r i).rows)
    h.data.prime h.data.width h.data.basis hr
  exact h.data.endCentral (fun i => arrows (z i).N.coords (r i).rows)
    (fun i => (z i).N.operatorRows) u h.data.operatorRows

theorem test (T : ∀ i, Module.End (ZMod (z i).p) (z i).N.V)
    (ht : Word Γ (fun i => Elimination.row (z i).N.coords.endomorphisms.tests (T i))) :
    Num Γ (fun i => bit (¬ ∀ j : Fin (r i).rows.length, T i ((r i).rows.get j) = 0)) := by
  let n := fun i => (r i).rows.length
  have all := Elimination.all_rows (xs := fun i => (r i).rows)
    (cs := fun i => (z i).N.coords.tests) h.data.width hr
  have vals := (h.data.liftFin n).endEval (fun b => T b.1)
    (fun b => (r b.1).rows.get b.2) (ht.liftFin n) all
  have checks := Elimination.vanishes (Γ := Γ.bindFin n)
    (fun b => (z b.1).N.coords) (fun b => T b.1 ((r b.1).rows.get b.2)) vals
  exact bit_not (First.Quartic.LabelScheme.bit_forall (n := n)
    (q := fun i j => T i ((r i).rows.get j) = 0)
    (Elimination.count (xs := fun i => (r i).rows) hr) checks)

theorem select (a : ∀ i, Chosen (z i).N (r i).rows) :
    Word Γ (fun i => Elimination.row (z i).N.coords.endomorphisms.tests (a i).cut) := by
  let l := fun i => candidates (z i).N (r i).rows
  let n := fun i => (l i).length
  have w := h.candidates_word r hr
  have vals := Elimination.all_rows (xs := l) h.data.endWidth w
  have p := (read (z := fun b : Σ i, Fin (n i) => z b.1) (h.write.liftFin n)).test
    (fun b => r b.1) (hr.liftFin n) (fun b => (l b.1).get b.2) vals
  have index := first_num (Q := fun i => live (z i).N (r i).rows)
    (fun i => (a i).exists_live) (Elimination.count (xs := l) w) p
  exact Elimination.row_at (xs := l) h.data.endWidth w
    (i := fun i => Machine.first (a i).exists_live) index

end Read

end GIE.Vectors.Query
