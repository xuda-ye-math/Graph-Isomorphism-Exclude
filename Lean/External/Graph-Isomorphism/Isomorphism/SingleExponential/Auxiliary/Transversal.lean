module

public import Isomorphism.SingleExponential.Auxiliary.Slice

@[expose] public section

/-!
# The pure mixed requests in transversal order

The two machine scans compute residual generators and tails from the
same numbered generator list and cap. The merge accepts independent
compressed generator choices for all nonempty replies. It then solves
for a correcting unit at the representative of the combined coset.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra

namespace Slice

variable (s : Slice)

abbrev Run := ∀ r, Corrected (s.request r).input

abbrev combine (run : s.Run) : s.full.input.Reply :=
  let := s.b.x.N.A.ambientEq
  s.split.merge fun r => (run r).forget

abbrev finish (run : s.Run) :=
  corrected s.full.job.q s.full.job.e (s.combine run)

abbrev small (cap : ℕ) (h : Nat.card s.H ≤ cap) : s.Run :=
  fun r => Small.solve (s.request r).job.q (s.request r).job.e cap h

end Slice

variable {α : Type} {Γ : Context α} {s : α → Slice}

structure Display (Γ : Context α) (s : α → Slice) : Prop where
  visible : Prime.Visible Γ (fun i => (s i).b.x)
  regular : ∀ i, Anchored (s i).b.x.N.R.domain
  faithful : ∀ i, Span.Faithful (s i).b.x
  shown : Cover.Shown Γ (fun i => Cover.board (s i).b.x.a) (fun i => (s i).b.I)
  cap : Num Γ (fun i => (s i).cap)
  source : Word Γ (fun i => (s i).b.x.rows (s i).source)
  target : Word Γ (fun i => (s i).b.x.rows (s i).target)
  tail : Scan.Table Γ (fun i => (s i).b.x.amb (s i).z)

namespace Display

variable (h : Display Γ s)
include h

theorem gens : PermList Γ (fun i => (s i).ambient.map (s i).b.f) :=
  h.visible.groupGenerators (fun i => (s i).b.i) h.shown

theorem reps : PermList Γ (fun i => (s i).reps.map (s i).b.f) :=
  Solvable.Selection.tails_word (fun i => (s i).K) (fun i => (s i).b.f)
    (fun i => (s i).ambient) (fun i => (s i).check) (fun i => (s i).ok)
    h.visible.total h.cap h.gens (fun i => (s i).index)
    (cosetMatches (b := fun i => (s i).b) h.visible h.regular)

theorem pure : PermList Γ (fun i => (s i).gens.map (s i).u) := by
  have m := Solvable.Selection.small_word (fun i => (s i).K) (fun i => (s i).b.f)
    (fun i => (s i).ambient) (fun i => (s i).check) (fun i => (s i).ok)
    h.visible.total h.cap h.gens (fun i => (s i).index)
    (cosetMatches (b := fun i => (s i).b) h.visible h.regular)
  exact Word.congr m fun i => congrArg (Codec.permutation _).list.put (s i).images.symm

theorem full : Visible Γ (fun i => (s i).full) :=
  ⟨h.visible.seen,h.faithful,h.source,h.target,h.tail,h.visible.total,h.gens⟩

set_option maxHeartbeats 750000 in
theorem requests : Visible (Γ.bindFin fun i => (s i).reps.length)
    (fun z => (s z.1).request ((s z.1).reps.get z.2)) := by
  let l := fun i => (s i).reps
  let m := fun i => (l i).length
  have w := Atom.Probe.entries (l := l) (f := fun i => (s i).b.f) h.reps h.visible.total
  refine ⟨h.visible.seen.liftFin m,fun z => h.faithful z.1,h.source.liftFin m,
    h.target.liftFin m,?_,h.visible.total.liftFin m,Word.liftFin h.pure m⟩
  have z := w.mul (h.tail.liftFin m) (h.visible.total.liftFin m)
  refine Word.congr z ?_
  intro z
  change _ = (Codec.permutation _).put ((s z.1).b.x.amb
    (((l z.1).get z.2).val * (s z.1).z))
  rw [map_mul]
  rfl

theorem finish (run : ∀ i, (s i).Run)
    (hr : Word (Γ.bindFin fun i => (s i).reps.length) (fun z =>
      ((s z.1).request ((s z.1).reps.get z.2)).job.encode
        (run z.1 ((s z.1).reps.get z.2)))) :
    Word Γ (fun i => (s i).full.job.encode ((s i).finish (run i))) := by
  let l := fun i => (s i).reps
  let m := fun i => (l i).length
  let r := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have w := forget_word (x := fun z : Σ i, Fin (m i) => ((s z.1).request (r z)).job)
    (h.visible.total.liftFin m) (fun z => run z.1 (r z)) hr
  exact SplitRAM.finish (x := fun i => (s i).full.job) (K := fun i => (s i).H)
    (Y := fun i => (s i).b.I) (fun i => (s i).split) (fun i g => (run i g).forget)
    h.visible.total h.reps w h.full.tests

theorem small {cap : α → ℕ} (hc : Num Γ cap) (bound : ∀ i, Nat.card (s i).H ≤ cap i) :
    Word Γ (fun i => (s i).full.job.encode ((s i).finish ((s i).small (cap i) (bound i)))) :=
  h.finish (fun i => (s i).small (cap i) (bound i))
    (h.requests.small (hc.liftFin fun i => (s i).reps.length) (fun z => bound z.1))

end Display
end GI.RAM.Auxiliary.SingleExponential.Mixed
