module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Matrix
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Pointwise

@[expose] public section

/-!
# One orbit-span extension and its storage bound
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable (h : Prime.Visible Γ x) (gs : ∀ i, List (x i).N.A.ambient)
    (hg : PermList Γ (fun i => (gs i).map (x i).amb))

include h hg


theorem enlarge (l : ∀ i, List (x i).N.V) (hl : Word Γ (fun i => (x i).rows (l i))) :
    Word Γ (fun i => (x i).rows ((x i).N.D.enlarge (gs i) (l i))) := by
  let m := fun i => (gs i).length
  let n := fun z : Σ i, Fin (m i) => (l z.1).length
  have v := entries h.seen hl
  have w := Atom.Probe.entries (l := gs) (f := fun i => (x i).amb) hg h.total
  have a := Archive.product (f := fun i => (x i).row) gs l
    (fun i z => (x i).N.D.action.act z.1 z.2)
    (Atom.Probe.count (l := gs) (f := fun i => (x i).amb) hg) v.count
    (RestoreRAM.actionAt ((h.seen.liftFin m).liftFin n)
      (fun z => (gs z.1.1).get z.1.2) (w.liftFin n) (fun z => (l z.1.1).get z.2)
      ((v.liftFin m).entries))
  exact append_rows (cs := fun i => (x i).r.tests) (xs := l) hl (rows (x := x) a)

omit h hg in
theorem size (y : Prime.Job) (s : List y.N.A.ambient) (v : y.N.V) (k : ℕ) :
    (y.rows (y.N.D.iterated y.b s v k)).length ≤
      capacity y.B.p (y.N.n+1) y.r.tests.length := by
  apply (rows_length y.r.tests _).trans
  have le : (y.N.D.iterated y.b s v k).length ≤ y.N.n + 1 := by
    cases k with
    | zero => simp [GI.Position.Batches.Context.iterated]
    | succ k =>
      rw [GI.Position.Batches.Context.iterated]
      exact (FiniteAlgebra.basisRows_correct y.b _).1.trans (Nat.le_succ _)
  exact Nat.add_le_add (Nat.add_le_add_right le _) (Nat.mul_le_mul_right _ le)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

